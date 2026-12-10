import Bargaining.BaronFerejohn.Specification

/-!
# Symmetric stationary equilibrium

The recognized player buys a minimum winning majority. The vote price is justified by
the value of starting a fresh round, which is derived from the feasible division and the
symmetry of the lottery. Optimality is checked against history-dependent deviations.
-/

namespace Bargaining.BaronFerejohn

open scoped BigOperators

noncomputable section

private theorem Game.size_pos (game : Game) : 0 < (game.n : ℝ) := by
  exact_mod_cast game.n_pos

private theorem Game.quota_le_size (game : Game) : game.quota ≤ game.n := by
  unfold Game.quota
  have := game.n_pos
  omega

/-- The proposed value from the beginning of a fresh round. -/
def Game.fairValue (game : Game) : ℝ := 1 / (game.n : ℝ)

/-- The equilibrium reservation value after a rejected proposal. -/
def Game.votePrice (game : Game) : ℝ := game.delta / (game.n : ℝ)

/-- The proposer keeps the pie net of the cost of other votes in a minimal majority. -/
def Game.proposerShare (game : Game) : ℝ :=
  1 - (game.n / 2 : ℕ) * game.votePrice

private theorem Game.votePrice_nonneg (game : Game) : 0 ≤ game.votePrice :=
  div_nonneg game.delta_nonneg game.size_pos.le

theorem Game.price_le_proposerShare (game : Game) : game.votePrice ≤ game.proposerShare := by
  have hquota : ((game.n / 2 : ℕ) : ℝ) + 1 ≤ (game.n : ℝ) := by
    exact_mod_cast (game.quota_le_size : game.n / 2 + 1 ≤ game.n)
  have hprice : game.votePrice ≤ game.fairValue :=
    div_le_div_of_nonneg_right game.delta_le_one game.size_pos.le
  have hcost : (((game.n / 2 : ℕ) : ℝ) + 1) * game.votePrice ≤ 1 := calc
    _ ≤ (((game.n / 2 : ℕ) : ℝ) + 1) * game.fairValue :=
      mul_le_mul_of_nonneg_left hprice (by positivity)
    _ ≤ 1 := by
      rw [Game.fairValue, mul_one_div, div_le_iff₀ game.size_pos, one_mul]
      exact hquota
  unfold Game.proposerShare
  linarith [show (((game.n / 2 : ℕ) : ℝ) + 1) * game.votePrice =
    (game.n / 2 : ℕ) * game.votePrice + game.votePrice by ring]

theorem Game.price_lt_proposerShare (game : Game) (hsize : 3 ≤ game.n) :
    game.votePrice < game.proposerShare := by
  have hquota_nat : game.n / 2 + 1 < game.n := by omega
  have hquota : ((game.n / 2 : ℕ) : ℝ) + 1 < (game.n : ℝ) := by
    exact_mod_cast hquota_nat
  have hprice : game.votePrice ≤ game.fairValue :=
    div_le_div_of_nonneg_right game.delta_le_one game.size_pos.le
  have hcost : (((game.n / 2 : ℕ) : ℝ) + 1) * game.votePrice < 1 := calc
    _ ≤ (((game.n / 2 : ℕ) : ℝ) + 1) * game.fairValue :=
      mul_le_mul_of_nonneg_left hprice (by positivity)
    _ < 1 := by
      rw [Game.fairValue, mul_one_div, div_lt_iff₀ game.size_pos, one_mul]
      exact hquota
  unfold Game.proposerShare
  linarith [show (((game.n / 2 : ℕ) : ℝ) + 1) * game.votePrice =
    (game.n / 2 : ℕ) * game.votePrice + game.votePrice by ring]

/-- The first positions in the permutation form the proposed winning coalition. -/
def Game.coalition (game : Game) (draw : game.Draw) : Finset game.Player :=
  (Finset.univ.map (Fin.castLEEmb game.quota_le_size)).map draw.toEmbedding

private theorem Game.mem_coalition (game : Game) (draw : game.Draw) (player : game.Player) :
    player ∈ game.coalition draw ↔ (draw.symm player).val < game.quota := by
  rw [Game.coalition, Finset.mem_map_equiv, Finset.mem_map]
  constructor
  · rintro ⟨slot, _, hslot⟩
    rw [← hslot]
    exact slot.isLt
  · intro hslot
    exact ⟨⟨(draw.symm player).val, hslot⟩, Finset.mem_univ _, Fin.ext rfl⟩

private theorem Game.coalition_card (game : Game) (draw : game.Draw) :
    (game.coalition draw).card = game.quota := by
  simp [Game.coalition]

private theorem Game.proposer_mem_coalition (game : Game) (draw : game.Draw) :
    game.proposer draw ∈ game.coalition draw := by
  rw [game.mem_coalition]
  simp [Game.proposer, Game.quota]

private theorem Game.coalition_relabel (game : Game) (relabel draw : game.Draw)
    (player : game.Player) :
    relabel player ∈ game.coalition (relabel * draw) ↔ player ∈ game.coalition draw := by
  rw [game.mem_coalition, game.mem_coalition]
  have hrank : (relabel * draw).symm (relabel player) = draw.symm player := by
    apply (relabel * draw).injective
    simp [Equiv.Perm.mul_apply]
  rw [hrank]

/-- On the canonical offer, invited responders receive exactly the vote price. -/
def Game.equilibriumShare (game : Game) (draw : game.Draw) (player : game.Player) : ℝ :=
  if player = game.proposer draw then game.proposerShare
  else if player ∈ game.coalition draw then game.votePrice else 0

private theorem Game.invited_card (game : Game) (draw : game.Draw) :
    ((game.coalition draw).erase (game.proposer draw)).card = game.n / 2 := by
  rw [Finset.card_erase_of_mem (game.proposer_mem_coalition draw), game.coalition_card]
  simp [Game.quota]

private theorem Game.equilibriumShare_sum (game : Game) (draw : game.Draw) :
    ∑ player, game.equilibriumShare draw player = 1 := by
  let invited := (game.coalition draw).erase (game.proposer draw)
  calc
    _ = (∑ player, if player = game.proposer draw then game.proposerShare else 0) +
        ∑ player, if player ∈ invited then game.votePrice else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro player _
      by_cases hp : player = game.proposer draw <;>
        simp [Game.equilibriumShare, invited, hp]
    _ = game.proposerShare + (game.n / 2 : ℕ) * game.votePrice := by
      rw [Finset.sum_ite_mem]
      simp [invited, game.invited_card]
    _ = 1 := by simp [Game.proposerShare]

private theorem Game.equilibriumShare_nonneg (game : Game) (draw : game.Draw)
    (player : game.Player) : 0 ≤ game.equilibriumShare draw player := by
  unfold Game.equilibriumShare
  split
  · exact game.votePrice_nonneg.trans game.price_le_proposerShare
  · split
    · exact game.votePrice_nonneg
    · exact le_rfl

private theorem Game.equilibriumShare_relabel (game : Game) (relabel draw : game.Draw)
    (player : game.Player) :
    game.equilibriumShare (relabel * draw) (relabel player) =
      game.equilibriumShare draw player := by
  simp [Game.equilibriumShare, Game.proposer, Equiv.Perm.mul_apply, game.coalition_relabel]

private theorem Game.average_relabel (game : Game) (relabel : game.Draw)
    (payoff : game.Draw → ℝ) :
    game.average (fun draw => payoff (relabel * draw)) = game.average payoff := by
  unfold Game.average
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft relabel) payoff

/-- Relabeling-invariant draws allocate any symmetric division of the unit pie equally ex ante. -/
private theorem Game.symmetric_average (game : Game) (share : game.Draw → game.Player → ℝ)
    (hsym : ∀ relabel draw player, share (relabel * draw) (relabel player) = share draw player)
    (hbudget : ∀ draw, ∑ player, share draw player = 1) (player : game.Player) :
    game.average (fun draw => share draw player) = game.fairValue := by
  have hequal (other : game.Player) :
      game.average (fun draw => share draw other) =
        game.average (fun draw => share draw player) := by
    let relabel := Equiv.swap player other
    rw [← game.average_relabel relabel (fun draw => share draw other)]
    congr 1
    funext draw
    simpa only [relabel, Equiv.swap_apply_left] using hsym relabel draw player
  have hsum : (∑ other, game.average (fun draw => share draw other)) = 1 := by
    calc
      _ = game.average (fun draw => ∑ other, share draw other) := by
        unfold Game.average
        rw [← Finset.sum_div, Finset.sum_comm]
      _ = 1 := by simp [hbudget]
  have htotal : (game.n : ℝ) * game.average (fun draw => share draw player) = 1 := by
    simpa only [hequal, Finset.sum_const, nsmul_eq_mul, Finset.card_fin] using hsum
  exact (eq_div_iff (ne_of_gt game.size_pos)).2 (by simpa [mul_comm] using htotal)

/-- Every member has the same probability of recognition. -/
theorem Game.uniform_recognition (game : Game) (player : game.Player) :
    game.average (fun draw => if game.proposer draw = player then 1 else 0) =
      game.fairValue := by
  apply game.symmetric_average _ _ _ player
  · intro relabel draw member
    simp [Game.proposer, Equiv.Perm.mul_apply]
  · intro draw
    simp [eq_comm, Finset.sum_ite_eq']

private theorem Game.equilibriumShare_average (game : Game) (player : game.Player) :
    game.average (fun draw => game.equilibriumShare draw player) = game.fairValue :=
  game.symmetric_average _ game.equilibriumShare_relabel game.equilibriumShare_sum player

/-- A yes vote at or above the continuation value, including at indifference. -/
def Game.thresholdVote (game : Game) (offer : game.Offer) (player : game.Player) : Bool :=
  decide (game.votePrice ≤ offer.val player)

/-- The symmetric stationary proposal lottery and cutoff voting strategy. -/
def Game.stationary (game : Game) : Profile game where
  offer := fun _ draw => ⟨game.equilibriumShare draw,
    game.equilibriumShare_nonneg draw, (game.equilibriumShare_sum draw).le⟩
  vote := fun _ _ offer _ player => game.thresholdVote offer player

/-- A fixed voting decision is recorded if the player is still to vote. Otherwise the
public record is preserved. -/
private theorem Profile.final_vote_of_fixed {game : Game} (profile : Profile game)
    (history : History game) (draw : game.Draw) (offer : game.Offer) (player : game.Player)
    (vote : Bool) (remaining : List game.Player) (ballot : game.Ballot)
    (hfixed : player ∈ remaining → ∀ cast, profile.vote history draw offer cast player = vote) :
    profile.collectVotes history draw offer remaining ballot player =
      if player ∈ remaining then some vote else ballot player := by
  induction remaining generalizing ballot with
  | nil => simp [Profile.collectVotes]
  | cons voter remaining ih =>
    rw [Profile.collectVotes, ih _ (fun hmem => hfixed (List.mem_cons_of_mem _ hmem))]
    by_cases hmem : player ∈ remaining
    · simp [hmem]
    · by_cases hvoter : player = voter
      · subst voter
        simp [hmem, hfixed (List.mem_cons_self)]
      · simp [hmem, hvoter, Function.update_of_ne]

/-- The prescribed cutoff on any ballot input, including total-function extensions off
the legal voting tree. -/
def Profile.VotesAtFairPrice {game : Game} (profile : Profile game) : Prop :=
  ∀ history draw offer ballot voter, profile.vote history draw offer ballot voter =
    game.thresholdVote offer voter

private theorem Profile.final_vote_at_fairPrice {game : Game} {profile : Profile game}
    (hvote : profile.VotesAtFairPrice) (history : History game)
    (draw : game.Draw) (offer : game.Offer) (remaining : List game.Player)
    (ballot : game.Ballot) (player : game.Player) :
    (profile.votingRound history draw offer remaining ballot).ballot player =
      if player ∈ remaining then some (game.thresholdVote offer player) else ballot player :=
  profile.final_vote_of_fixed history draw offer player _ remaining ballot
    (fun _ cast => hvote history draw offer cast player)

private theorem Profile.deviation_final_vote_of_other {game : Game}
    {profile deviation : Profile game} {player : game.Player}
    (hvote : profile.VotesAtFairPrice) (hdev : deviation.DeviatesOnly profile player)
    (history : History game) (draw : game.Draw) (offer : game.Offer)
    (remaining : List game.Player) (ballot : game.Ballot) {voter : game.Player}
    (hne : voter ≠ player) :
    (deviation.votingRound history draw offer remaining ballot).ballot voter =
      if voter ∈ remaining then some (game.thresholdVote offer voter) else ballot voter :=
  deviation.final_vote_of_fixed history draw offer voter _ remaining ballot
    (fun _ cast => (hdev.2 history draw offer cast voter hne).trans
      (hvote history draw offer cast voter))

theorem Game.discounted_fairValue (game : Game) :
    game.delta * game.fairValue = game.votePrice := by
  unfold Game.fairValue Game.votePrice
  rw [mul_one_div]

/-- Every canonical proposal is adopted in its first vote. -/
theorem Game.stationary_passes (game : Game) (history : History game) (draw : game.Draw) :
    game.Passes (game.stationary.playRound history draw).ballot := by
  rw [Game.Passes, ← game.coalition_card draw]
  apply Finset.card_le_card
  intro voter hcoalition
  have hpaid : game.votePrice ≤ game.equilibriumShare draw voter := by
    unfold Game.equilibriumShare
    split
    · exact game.price_le_proposerShare
    · simp
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [Profile.playRound, Profile.final_vote_at_fairPrice (fun _ _ _ _ _ => rfl),
    if_pos (List.mem_finRange voter)]
  exact congrArg some (decide_eq_true hpaid)

/-- With the prescribed continuation, the cutoff vote is optimal after any public prefix.
The other remaining voters use the cutoff regardless of previous votes. -/
theorem Profile.voting_optimal {game : Game} {profile deviation : Profile game}
    {player : game.Player} (hcutoff : profile.VotesAtFairPrice)
    (hdev : deviation.DeviatesOnly profile player)
    (history : History game) (draw : game.Draw) (offer : game.Offer)
    (remaining : List game.Player) (ballot : game.Ballot) :
    (deviation.votingRound history draw offer remaining ballot).payoff player game.fairValue ≤
      (profile.votingRound history draw offer remaining ballot).payoff player
        game.fairValue := by
  let actual := (deviation.votingRound history draw offer remaining ballot).ballot
  let baseline := (profile.votingRound history draw offer remaining ballot).ballot
  have hsames (voter : game.Player) (hne : voter ≠ player) :
      actual voter = baseline voter := by
    change (deviation.votingRound history draw offer remaining ballot).ballot voter =
      (profile.votingRound history draw offer remaining ballot).ballot voter
    rw [Profile.deviation_final_vote_of_other hcutoff hdev _ _ _ _ _ hne,
      Profile.final_vote_at_fairPrice hcutoff]
  have hsames_past (hmem : player ∉ remaining) : actual player = baseline player := by
    have hrecord := deviation.final_vote_of_fixed history draw offer player false remaining ballot
      (fun h _ => (hmem h).elim)
    change deviation.collectVotes history draw offer remaining ballot player = baseline player
    rw [hrecord, if_neg hmem]
    change ballot player =
      (profile.votingRound history draw offer remaining ballot).ballot player
    rw [Profile.final_vote_at_fairPrice hcutoff, if_neg hmem]
  change (if game.Passes actual then offer.val player else game.delta * game.fairValue) ≤
    if game.Passes baseline then offer.val player else game.delta * game.fairValue
  rw [game.discounted_fairValue]
  by_cases ha : game.Passes actual <;> by_cases hb : game.Passes baseline
  · simp [ha, hb]
  · simp only [if_pos ha, if_neg hb]
    apply le_of_not_ge
    intro habove
    apply hb (game.passes_of_yes_subset _ ha)
    intro voter hvote
    by_cases hvoter : voter = player
    · subst voter
      by_cases hmem : player ∈ remaining
      · simp [baseline, Profile.final_vote_at_fairPrice hcutoff, hmem, Game.thresholdVote, habove]
      · simpa only [hsames_past hmem] using hvote
    · simpa only [hsames voter hvoter] using hvote
  · simp only [if_neg ha, if_pos hb]
    by_contra! hbelow
    apply ha (game.passes_of_yes_subset _ hb)
    intro voter hvote
    by_cases hvoter : voter = player
    · subst voter
      by_cases hmem : player ∈ remaining
      · simp [baseline, Profile.final_vote_at_fairPrice hcutoff, hmem, Game.thresholdVote,
          not_le.mpr hbelow] at hvote
      · rwa [hsames_past hmem]
    · rwa [hsames voter hvoter]
  · simp [ha, hb]

/-- An adopted proposal by a deviating proposer must buy at least quota minus one other
votes. This bound allows a joint deviation in the offer and the proposer's own vote. -/
private theorem Profile.adopted_deviation_share_le {game : Game}
    {profile deviation : Profile game} {player : game.Player}
    (hcutoff : profile.VotesAtFairPrice) (hdev : deviation.DeviatesOnly profile player)
    (history : History game) (draw : game.Draw)
    (hpass : game.Passes (deviation.playRound history draw).ballot) :
    (deviation.playRound history draw).offer.val player ≤ game.proposerShare := by
  let round := deviation.playRound history draw
  let others := (game.yesVoters round.ballot).erase player
  have hquota : game.quota ≤ (game.yesVoters round.ballot).card := hpass
  have hcount : game.n / 2 ≤ others.card := by
    change game.n / 2 ≤ ((game.yesVoters round.ballot).erase player).card
    by_cases hmem : player ∈ game.yesVoters round.ballot
    · rw [Finset.card_erase_of_mem hmem]
      unfold Game.quota at hquota
      omega
    · simpa [Finset.erase_eq_of_notMem hmem] using (Nat.le_of_succ_le hquota)
  have hcost : (game.n / 2 : ℕ) * game.votePrice ≤
      ∑ voter ∈ others, round.offer.val voter := calc
    _ ≤ (others.card : ℝ) * game.votePrice :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) game.votePrice_nonneg
    _ = ∑ _ ∈ others, game.votePrice := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro voter hmem
      obtain ⟨hne, hyes⟩ := Finset.mem_erase.mp hmem
      have hvote := (Finset.mem_filter.mp hyes).2
      have hfinal : round.ballot voter =
          some (game.thresholdVote round.offer voter) := by
        change (deviation.votingRound history draw (deviation.offer history draw)
          (List.finRange game.n) (fun _ => none)).ballot voter =
          some (game.thresholdVote (deviation.offer history draw) voter)
        rw [Profile.deviation_final_vote_of_other hcutoff hdev _ _ _ _ _ hne,
          if_pos (List.mem_finRange voter)]
      rw [hfinal] at hvote
      exact of_decide_eq_true (Option.some.inj hvote)
  have hother : (∑ voter ∈ others, round.offer.val voter) ≤
      ∑ voter ∈ Finset.univ.erase player, round.offer.val voter :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun voter hmem => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hmem).1, Finset.mem_univ _⟩)
      (fun voter _ _ => round.offer.property.1 voter)
  have htotal := Finset.sum_erase_add Finset.univ round.offer.val (Finset.mem_univ player)
  have hbudget := round.offer.property.2
  change round.offer.val player ≤ game.proposerShare
  unfold Game.proposerShare
  linarith

private theorem Profile.deviating_round_le {game : Game} {profile deviation : Profile game}
    {player : game.Player} (hvote : profile.VotesAtFairPrice)
    (hdev : deviation.DeviatesOnly profile player)
    (hpass : ∀ history draw, game.Passes (profile.playRound history draw).ballot)
    (hretain : ∀ history draw, (profile.offer history draw).val (game.proposer draw) =
      game.proposerShare)
    (history : History game) (draw : game.Draw) {continuation : ℝ}
    (hcontinue : continuation ≤ game.fairValue) :
    (deviation.playRound history draw).payoff player continuation ≤
      (profile.offer history draw).val player := by
  apply ((deviation.playRound history draw).payoff_mono player hcontinue).trans
  by_cases hproposer : game.proposer draw = player
  · have hshare := (hretain history draw)
    rw [hproposer] at hshare
    rw [hshare, Round.payoff, game.discounted_fairValue]
    split
    · exact Profile.adopted_deviation_share_le hvote hdev history draw ‹_›
    · exact game.price_le_proposerShare
  · have hsame := hdev.1 history draw hproposer
    calc
      _ = (deviation.votingRound history draw (profile.offer history draw)
          (List.finRange game.n) (fun _ => none)).payoff player game.fairValue := by
        simp only [Profile.playRound, hsame]
      _ ≤ (profile.playRound history draw).payoff player game.fairValue :=
        Profile.voting_optimal hvote hdev history draw _ _ _
      _ = _ := by rw [Round.payoff, if_pos (hpass history draw)]; rfl

private theorem Profile.deviation_truncated_le {game : Game} {profile deviation : Profile game}
    {player : game.Player} (hvote : profile.VotesAtFairPrice)
    (hdev : deviation.DeviatesOnly profile player)
    (hpass : ∀ history draw, game.Passes (profile.playRound history draw).ballot)
    (hretain : ∀ history draw, (profile.offer history draw).val (game.proposer draw) =
      game.proposerShare)
    (haverage : ∀ history, game.average (fun draw => (profile.offer history draw).val player) =
      game.fairValue)
    (horizon : ℕ) (history : History game) :
    deviation.truncatedPayoff player horizon history ≤ game.fairValue := by
  induction horizon generalizing history with
  | zero => exact div_nonneg zero_le_one game.size_pos.le
  | succ horizon ih =>
    rw [Profile.truncatedPayoff, ← haverage history]
    exact game.average_mono fun draw =>
      Profile.deviating_round_le hvote hdev hpass hretain history draw (ih _)

/-- The payoff at every round start for immediately adopted, fairly averaged offers. -/
theorem Profile.value_of_immediate_agreement {game : Game} {profile : Profile game}
    (hpass : ∀ history draw, game.Passes (profile.playRound history draw).ballot)
    (haverage : ∀ history player,
      game.average (fun draw => (profile.offer history draw).val player) = game.fairValue)
    (player : game.Player) (history : History game) :
    profile.value player history = game.fairValue := by
  have hsucc (horizon : ℕ) : profile.truncatedPayoff player (horizon + 1) history =
      game.fairValue := by
    simp only [Profile.truncatedPayoff, Round.payoff, hpass, if_true]
    exact haverage history player
  unfold Profile.value
  apply le_antisymm
  · apply ciSup_le
    intro horizon
    cases horizon with
    | zero => exact div_nonneg zero_le_one game.size_pos.le
    | succ horizon => exact (hsucc horizon).le
  · rw [← hsucc 0]
    have hbounded : BddAbove (Set.range fun horizon =>
        profile.truncatedPayoff player horizon history) :=
      ⟨1, fun _ ⟨horizon, heq⟩ => heq ▸ profile.truncatedPayoff_le_one player horizon history⟩
    exact le_ciSup hbounded (0 + 1)

/-- Immediate agreement, fair averages, the maximum proposer share and cutoff voting
suffice for subgame perfection against history-dependent deviations. -/
theorem Profile.isSubgamePerfect_of_fair_offers {game : Game} {profile : Profile game}
    (hvote : profile.VotesAtFairPrice)
    (hpass : ∀ history draw, game.Passes (profile.playRound history draw).ballot)
    (hretain : ∀ history draw, (profile.offer history draw).val (game.proposer draw) =
      game.proposerShare)
    (haverage : ∀ history player,
      game.average (fun draw => (profile.offer history draw).val player) = game.fairValue) :
    IsSubgamePerfect profile := by
  have hvalue := Profile.value_of_immediate_agreement hpass haverage
  have hbound (player : game.Player) (deviation : Profile game)
      (hdev : deviation.DeviatesOnly profile player) (history : History game) :
      deviation.value player history ≤ game.fairValue :=
    ciSup_le fun horizon => Profile.deviation_truncated_le hvote hdev hpass hretain
      (fun h => haverage h player) horizon history
  constructor
  · intro player deviation hdev history
    rw [hvalue]
    exact hbound player deviation hdev history
  · intro player deviation hdev history draw
    unfold Profile.roundValue
    have hpayout (value : ℝ) : (profile.playRound history draw).payoff player value =
        (profile.offer history draw).val player := by
      rw [Round.payoff, if_pos (hpass history draw)]
      rfl
    rw [hpayout]
    exact Profile.deviating_round_le hvote hdev hpass hretain history draw (hbound _ _ hdev _)
  · intro player deviation hdev history draw offer remaining ballot
    unfold Profile.roundValue
    rw [hvalue]
    exact ((deviation.votingRound history draw offer remaining ballot).payoff_mono player
      (hbound _ _ hdev _)).trans
        (Profile.voting_optimal hvote hdev history draw offer remaining ballot)

/-- Symmetry and immediate agreement give each member one nth of the pie before recognition. -/
theorem Game.stationary_value (game : Game) (player : game.Player) (history : History game) :
    game.stationary.value player history = game.fairValue :=
  Profile.value_of_immediate_agreement game.stationary_passes
    (fun _ => game.equilibriumShare_average) player history

/-- The vote cutoff equals the discounted value of starting the game again. -/
theorem Game.stationary_rejection_value (game : Game) (player : game.Player)
    (history : History game) :
    game.delta * game.stationary.value player history = game.votePrice := by
  rw [game.stationary_value, game.discounted_fairValue]

/-- No history-dependent unilateral deviation improves the payoff in the canonical profile. -/
theorem Game.stationary_isSubgamePerfect (game : Game) : IsSubgamePerfect game.stationary :=
  Profile.isSubgamePerfect_of_fair_offers (fun _ _ _ _ _ => rfl) game.stationary_passes
    (fun _ _ => by simp [Game.stationary, Game.equilibriumShare])
    (fun _ => game.equilibriumShare_average)

/-- Existence of the symmetric stationary equilibrium with immediate agreement and a strict
proposer advantage in a closed-rule majority legislature. -/
theorem symmetric_stationary_equilibrium (game : Game) (hsize : 3 ≤ game.n) :
    ∃ profile : Profile game, IsSubgamePerfect profile ∧ SymmetricStationaryOutcome profile := by
  refine ⟨game.stationary, game.stationary_isSubgamePerfect, ?_⟩
  constructor
  · exact game.uniform_recognition
  · intros
    rfl
  · intro _ relabel draw player
    exact game.equilibriumShare_relabel relabel draw player
  · intros
    rfl
  · exact game.stationary_value
  · intro history draw
    refine ⟨(game.coalition draw).erase (game.proposer draw), by simp, game.invited_card draw,
      by simp [Game.stationary, Game.equilibriumShare, Game.proposerShare, Game.votePrice], ?_⟩
    intro player hne
    simp [Game.stationary, Game.equilibriumShare, Game.votePrice, hne]
  · exact game.stationary_passes
  · intro history draw player hne
    change game.equilibriumShare draw player < game.equilibriumShare draw (game.proposer draw)
    rw [Game.equilibriumShare, if_neg hne, Game.equilibriumShare, if_pos rfl]
    split
    · exact game.price_lt_proposerShare hsize
    · exact game.votePrice_nonneg.trans_lt (game.price_lt_proposerShare hsize)

end

end Bargaining.BaronFerejohn
