import Bargaining.BaronFerejohn.Equilibrium

/-!
# Continuation values and proposal deviations

These definitions and lemmas connect the extensive game to the necessity calculation.
They apply to arbitrary profiles and do not presume a symmetric equilibrium.
-/

namespace Bargaining.BaronFerejohn

open scoped BigOperators
open Filter

noncomputable section

/-- The value of starting another round is independent of the past. -/
def Profile.StationaryValues {game : Game} (profile : Profile game)
    (values : game.Player → ℝ) : Prop :=
  ∀ player history, profile.value player history = values player

/-- Members whose proposed share meets their discounted continuation value. -/
def Game.supporters (game : Game) (values : game.Player → ℝ) (offer : game.Offer) :
    Finset game.Player :=
  Finset.univ.filter fun player => game.delta * values player ≤ offer.val player

/-- Completing a fresh vote on any proposal gives each member's sincere cutoff ballot.
The refinement module derives this property by backward induction on voting. -/
def Profile.CutoffVoting {game : Game} (profile : Profile game)
    (values : game.Player → ℝ) : Prop :=
  ∀ history draw offer player,
    (profile.votingRound history draw offer (List.finRange game.n) (fun _ => none)).ballot player =
      some (decide (game.delta * values player ≤ offer.val player))

/-- No accepted alternative offer gives the recognized proposer more. -/
def Profile.OptimalProposalsAt {game : Game} (profile : Profile game)
    (values : game.Player → ℝ) : Prop :=
  ∀ history draw offer, game.quota ≤ (game.supporters values offer).card →
    offer.val (game.proposer draw) ≤
      profile.roundValue history (profile.playRound history draw) (game.proposer draw)

/-- The number of yes votes is the number of members offered their reservation value. -/
theorem Profile.voting_passes_iff_supporters {game : Game} {profile : Profile game}
    {values : game.Player → ℝ} (hcutoff : profile.CutoffVoting values)
    (history : History game) (draw : game.Draw) (offer : game.Offer) :
    game.Passes
        (profile.votingRound history draw offer (List.finRange game.n) (fun _ => none)).ballot
      ↔ game.quota ≤ (game.supporters values offer).card := by
  have hset :
      game.yesVoters
          (profile.votingRound history draw offer (List.finRange game.n) (fun _ => none)).ballot =
        game.supporters values offer := by
    ext player
    simp [Game.yesVoters, Game.supporters, hcutoff history draw offer player]
  rw [Game.Passes, hset]

/-- The same counting rule applies to the proposals actually made by the profile. -/
theorem Profile.passes_iff_supporters {game : Game} {profile : Profile game}
    {values : game.Player → ℝ} (hcutoff : profile.CutoffVoting values)
    (history : History game) (draw : game.Draw) :
    game.Passes (profile.playRound history draw).ballot ↔
      game.quota ≤ (game.supporters values (profile.offer history draw)).card :=
  Profile.voting_passes_iff_supporters hcutoff history draw _

/-- An accepted proposal can be substituted by its proposer as a unilateral deviation. -/
theorem IsSubgamePerfect.optimalProposalsAt {game : Game} {profile : Profile game}
    {values : game.Player → ℝ} (hspe : IsSubgamePerfect profile)
    (hcutoff : profile.CutoffVoting values) : profile.OptimalProposalsAt values := by
  classical
  intro history draw offer hpass
  let player := game.proposer draw
  let deviation : Profile game :=
    ⟨fun h d => if game.proposer d = player then offer else profile.offer h d, profile.vote⟩
  have hdev : deviation.DeviatesOnly profile player :=
    ⟨fun h d hne => if_neg hne, fun _ _ _ _ _ _ => rfl⟩
  have hcollect (remaining : List game.Player) (ballot : game.Ballot) :
      deviation.collectVotes history draw offer remaining ballot =
        profile.collectVotes history draw offer remaining ballot := by
    induction remaining generalizing ballot with
    | nil => rfl
    | cons voter remaining ih =>
      simp only [Profile.collectVotes]
      exact ih _
  have hround :
      deviation.playRound history draw =
        profile.votingRound history draw offer (List.finRange game.n) (fun _ => none) := by
    have hoffer : deviation.offer history draw = offer := by simp [deviation, player]
    rw [Profile.playRound, hoffer, Profile.votingRound, Profile.votingRound, hcollect]
  have h := hspe.afterRecognition player deviation hdev history draw
  rw [hround, Profile.roundValue, Round.payoff,
    if_pos ((Profile.voting_passes_iff_supporters hcutoff history draw offer).mpr hpass)] at h
  exact h

/-- Averaging over recognition commutes with summing individual payoffs. -/
theorem Game.sum_average {ι : Type*} [Fintype ι] (game : Game) (payoff : game.Draw → ι → ℝ) :
    (∑ i, game.average (fun draw => payoff draw i)) =
      game.average (fun draw => ∑ i, payoff draw i) := by
  unfold Game.average
  rw [← Finset.sum_div, Finset.sum_comm]

/-- A function of the proposer alone has the uniform average over members. -/
theorem Game.average_by_proposer (game : Game) (f : game.Player → ℝ) :
    game.average (fun draw => f (game.proposer draw)) = (∑ player, f player) / (game.n : ℝ) := by
  classical
  have hterm (player : game.Player) :
      game.average (fun draw => if game.proposer draw = player then f player else 0) =
        f player / (game.n : ℝ) := by
    have hmul : (fun draw => if game.proposer draw = player then f player else 0) =
        (fun draw => f player * (if game.proposer draw = player then 1 else 0)) := by
      funext draw
      split <;> simp_all
    rw [hmul]
    calc
      _ = f player * game.average (fun draw => if game.proposer draw = player then 1 else 0) := by
        simp only [Game.average]
        rw [← Finset.mul_sum, mul_div_assoc]
      _ = _ := by rw [game.uniform_recognition, Game.fairValue, mul_one_div]
  calc
    _ = game.average
        (fun draw => ∑ player, if game.proposer draw = player then f player else 0) := by
      congr 1
      funext draw
      simp [eq_comm, Finset.sum_ite_eq']
    _ = ∑ player, game.average (fun draw => if game.proposer draw = player then f player else 0) :=
      (game.sum_average _).symm
    _ = ∑ player, f player / (game.n : ℝ) := Finset.sum_congr rfl fun p _ => hterm p
    _ = _ := (Finset.sum_div _ _ _).symm

/-- Infinite-horizon continuation values are nonnegative. -/
theorem Profile.value_nonneg {game : Game} (profile : Profile game) (player : game.Player)
    (history : History game) : 0 ≤ profile.value player history := by
  have hbounded : BddAbove (Set.range fun horizon =>
      profile.truncatedPayoff player horizon history) :=
    ⟨1, fun _ ⟨horizon, h⟩ => h ▸ profile.truncatedPayoff_le_one player horizon history⟩
  exact (profile.truncatedPayoff_nonneg player 0 history).trans (le_ciSup hbounded 0)

/-- At each horizon, the sum of expected payoffs is bounded by the pie. -/
theorem Profile.sum_truncatedPayoff_le_one {game : Game} (profile : Profile game)
    (horizon : ℕ) (history : History game) :
    (∑ player, profile.truncatedPayoff player horizon history) ≤ 1 := by
  induction horizon generalizing history with
  | zero => simp [Profile.truncatedPayoff]
  | succ horizon ih =>
    simp only [Profile.truncatedPayoff]
    rw [game.sum_average, ← game.average_const 1]
    apply game.average_mono
    intro draw
    let round := profile.playRound history draw
    change (∑ player, round.payoff player
      (profile.truncatedPayoff player horizon (round :: history))) ≤ 1
    by_cases hpass : game.Passes round.ballot
    · simpa only [Round.payoff, if_pos hpass] using round.offer.property.2
    · simp only [Round.payoff, if_neg hpass, ← Finset.mul_sum]
      calc
        _ ≤ game.delta * 1 := mul_le_mul_of_nonneg_left (ih _) game.delta_nonneg
        _ ≤ 1 := by simpa using game.delta_le_one

/-- Feasibility persists in the limit of the finite-horizon payoff vectors. -/
theorem Profile.sum_value_le_one {game : Game} (profile : Profile game)
    (history : History game) : (∑ player, profile.value player history) ≤ 1 := by
  apply le_of_tendsto
    (tendsto_finset_sum Finset.univ fun player _ => profile.tendsto_truncatedPayoff player history)
  exact Eventually.of_forall fun horizon => profile.sum_truncatedPayoff_le_one horizon history

/-- Starting a round gives the average of adoption or discounted continuation after recognition. -/
theorem Profile.value_eq_average_roundValue {game : Game} (profile : Profile game)
    (player : game.Player) (history : History game) :
    profile.value player history = game.average
      (fun draw => profile.roundValue history (profile.playRound history draw) player) := by
  have hround (draw : game.Draw) :
      Tendsto (fun horizon => (profile.playRound history draw).payoff player
        (profile.truncatedPayoff player horizon ((profile.playRound history draw) :: history)))
        atTop (nhds (profile.roundValue history (profile.playRound history draw) player)) := by
    simp only [Profile.roundValue, Round.payoff]
    split
    · exact tendsto_const_nhds
    · exact (profile.tendsto_truncatedPayoff _ _).const_mul _
  have hlim := (tendsto_finset_sum Finset.univ fun draw _ => hround draw).div_const
    (Fintype.card game.Draw : ℝ)
  have hshift := (profile.tendsto_truncatedPayoff player history).comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique hshift
  simpa only [Function.comp_apply, Profile.truncatedPayoff, Game.average] using hlim

end

end Bargaining.BaronFerejohn
