import Bargaining.BaronFerejohn.Refinement

/-!
# Sufficiency for balanced offers

Each proposer can choose any minimum coalition for each recognition draw. Balance
requires only the marginal incidence of invitations before recognition.
-/

namespace Bargaining.BaronFerejohn

open scoped BigOperators

noncomputable section

/-- The division induced by a proposer and the other members invited to the coalition. -/
def Game.invitationShare (game : Game) (proposer : game.Player)
    (invited : Finset game.Player) (player : game.Player) : ℝ :=
  if player = proposer then game.proposerShare
  else if player ∈ invited then game.votePrice else 0

private theorem Game.invitationShare_decompose (game : Game) {proposer : game.Player}
    {invited : Finset game.Player} (hout : proposer ∉ invited) (player : game.Player) :
    game.invitationShare proposer invited player =
      game.proposerShare * (if proposer = player then 1 else 0) +
        game.votePrice * (if player ∈ invited then 1 else 0) := by
  by_cases hp : player = proposer
  · subst player
    simp [Game.invitationShare, hout]
  · simp [Game.invitationShare, hp, Ne.symm hp]

/-- The proposal retaining the residual and paying the minimum coalition is feasible. -/
def Game.invitationOffer (game : Game) (proposer : game.Player)
    (invited : Finset game.Player) (hout : proposer ∉ invited)
    (hcard : invited.card = game.n / 2) : game.Offer := by
  have hn : 0 < (game.n : ℝ) := by exact_mod_cast game.n_pos
  have hprice : 0 ≤ game.votePrice := div_nonneg game.delta_nonneg hn.le
  refine ⟨game.invitationShare proposer invited, ?_, ?_⟩
  · intro player
    unfold Game.invitationShare
    split
    · exact hprice.trans game.price_le_proposerShare
    · split
      · exact hprice
      · exact le_rfl
  · apply le_of_eq
    simp only [game.invitationShare_decompose hout, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show (∑ player : game.Player, if proposer = player then (1 : ℝ) else 0) = 1 by simp]
    rw [Finset.sum_ite_mem]
    simp [hcard, Game.proposerShare, mul_comm]

/-- Balanced invitations at the given history, including the case where invitations are
unobservable in allocations because the vote price is zero. -/
def Profile.BalancedOffersAt {game : Game} (profile : Profile game) (history : History game) :
    Prop :=
  ∃ invited : game.Draw → Finset game.Player,
    (∀ draw, game.proposer draw ∉ invited draw ∧ (invited draw).card = game.n / 2 ∧
      ∀ player, (profile.offer history draw).val player =
        game.invitationShare (game.proposer draw) (invited draw) player) ∧
    (0 < game.delta → ∀ player,
      game.average (fun draw => if player ∈ invited draw then 1 else 0) =
        ((game.n / 2 : ℕ) : ℝ) / (game.n : ℝ))

/-- The balanced offer condition after any completed history. -/
def Profile.BalancedOffers {game : Game} (profile : Profile game) : Prop :=
  ∀ history, profile.BalancedOffersAt history

/-- Pointwise use of the cutoff implies its use at every possible branch of the ballot tree. -/
theorem Profile.cutoffVoteTree_of_votes_at_cutoff {game : Game} {profile : Profile game}
    {values : game.Player → ℝ} {history : History game} {draw : game.Draw} {offer : game.Offer}
    (hvote : ∀ ballot voter, profile.vote history draw offer ballot voter =
      game.cutoff values offer voter) (remaining : List game.Player) (ballot : game.Ballot) :
    profile.CutoffVoteTree values history draw offer remaining ballot := by
  induction remaining generalizing ballot with
  | nil => trivial
  | cons voter remaining ih => exact ⟨hvote _ _, ih _, ih _⟩

/-- The fair cutoff is the backward refinement at the fair continuation. -/
theorem Profile.VotesAtFairPrice.refinedVoting {game : Game} {profile : Profile game}
    (hvote : profile.VotesAtFairPrice) :
    profile.RefinedVoting (fun _ => game.fairValue) := by
  intro history draw offer
  apply (profile.refinedVoteTree_iff_cutoffVoteTree _ _ _ _ _ _
    (List.nodup_finRange game.n)).mpr
  apply Profile.cutoffVoteTree_of_votes_at_cutoff
  intro ballot voter
  rw [hvote]
  simp only [Game.cutoff, Game.thresholdVote, game.discounted_fairValue]

private theorem Profile.BalancedOffers.offer_average {game : Game} {profile : Profile game}
    (hbalanced : profile.BalancedOffers) (history : History game) (player : game.Player) :
    game.average (fun draw => (profile.offer history draw).val player) = game.fairValue := by
  obtain ⟨invited, hallocation, hbalance⟩ := hbalanced history
  have hsplit : (fun draw => (profile.offer history draw).val player) =
      fun draw => game.proposerShare * (if game.proposer draw = player then 1 else 0) +
        game.votePrice * (if player ∈ invited draw then 1 else 0) := by
    funext draw
    rw [(hallocation draw).2.2, game.invitationShare_decompose (hallocation draw).1]
  rw [hsplit]
  have havg (left right : game.Draw → ℝ) :
      game.average (fun draw => game.proposerShare * left draw + game.votePrice * right draw) =
        game.proposerShare * game.average left + game.votePrice * game.average right := by
    simp only [Game.average, Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
  rw [havg, game.uniform_recognition]
  have hterm : game.votePrice * game.average (fun draw => if player ∈ invited draw then 1 else 0) =
      game.votePrice * (((game.n / 2 : ℕ) : ℝ) / (game.n : ℝ)) := by
    by_cases hd : 0 < game.delta
    · rw [hbalance hd]
    · simp [Game.votePrice, le_antisymm (le_of_not_gt hd) game.delta_nonneg]
  rw [hterm]
  unfold Game.proposerShare Game.fairValue
  ring

/-- A balanced offer is accepted when voting follows the fair cutoff. -/
theorem Profile.BalancedOffers.passes {game : Game} {profile : Profile game}
    (hbalanced : profile.BalancedOffers)
    (hcutoff : profile.CutoffVoting (fun _ => game.fairValue)) :
    ∀ history draw, game.Passes (profile.playRound history draw).ballot := by
  intro history draw
  obtain ⟨invited, hallocation, _⟩ := hbalanced history
  obtain ⟨hout, hcard, hshare⟩ := hallocation draw
  apply (Profile.passes_iff_supporters hcutoff history draw).mpr
  rw [show game.quota = (insert (game.proposer draw) (invited draw)).card by
    rw [Finset.card_insert_of_notMem hout, hcard, Game.quota]]
  apply Finset.card_le_card
  intro player hmem
  simp only [Game.supporters, Finset.mem_filter, Finset.mem_univ, true_and,
    game.discounted_fairValue, hshare, Game.invitationShare]
  by_cases hp : player = game.proposer draw
  · simpa only [if_pos hp] using game.price_le_proposerShare
  · have hsub := (Finset.mem_insert.mp hmem).resolve_left hp
    simp [hp, hsub]

/-- The profiles described by the offer rule and the fair cutoff are stationary perfect
equilibria of the infinite game. -/
theorem Profile.BalancedOffers.suffices {game : Game} {profile : Profile game}
    (hbalanced : profile.BalancedOffers) (hvote : profile.VotesAtFairPrice) :
    IsSubgamePerfect profile ∧ profile.StationaryValues (fun _ => game.fairValue) ∧
      profile.RefinedVoting (fun _ => game.fairValue) := by
  have hrefined := hvote.refinedVoting
  have hpass := hbalanced.passes hrefined.cutoffVoting
  refine ⟨Profile.isSubgamePerfect_of_fair_offers hvote hpass ?_ hbalanced.offer_average,
    Profile.value_of_immediate_agreement hpass hbalanced.offer_average, hrefined⟩
  intro history draw
  obtain ⟨invited, hallocation, _⟩ := hbalanced history
  rw [(hallocation draw).2.2]
  simp [Game.invitationShare]

end

end Bargaining.BaronFerejohn
