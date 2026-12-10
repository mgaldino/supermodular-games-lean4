import Mathlib

/-!
# The closed-rule Baron–Ferejohn game

A permutation supplies the uniform proposer draw and the proposer's lottery over offers.
The proposal is followed by public yes/no votes in a fixed order. Rejection starts another
round with the same legislature.

See Baron and Ferejohn (1989), *Bargaining in Legislatures*, pp. 1183–1187 and Proposition 3.
-/

namespace Bargaining.BaronFerejohn

open scoped BigOperators

noncomputable section

/-- A nonempty legislature with a common discount factor. -/
structure Game where
  n : ℕ
  n_pos : 0 < n
  delta : ℝ
  delta_nonneg : 0 ≤ delta
  delta_le_one : delta ≤ 1

/-- Player labels give the fixed order of voting. -/
abbrev Game.Player (game : Game) := Fin game.n

/-- A uniform permutation supplies recognition and the proposal lottery. -/
abbrev Game.Draw (game : Game) := Equiv.Perm game.Player

/-- A division of at most one unit among the legislators. -/
def Game.Feasible (game : Game) (share : game.Player → ℝ) : Prop :=
  (∀ player, 0 ≤ share player) ∧ ∑ player, share player ≤ 1

/-- An offer is feasible by construction. -/
abbrev Game.Offer (game : Game) := {share // game.Feasible share}

/-- The number of yes votes required for strict majority. -/
def Game.quota (game : Game) : ℕ := game.n / 2 + 1

/-- Recognition goes to the first player in the uniform draw. -/
def Game.proposer (game : Game) (draw : game.Draw) : game.Player :=
  draw ⟨0, game.n_pos⟩

/-- Equal-weight expectation over the round draw. -/
def Game.average (game : Game) (payoff : game.Draw → ℝ) : ℝ :=
  (∑ draw, payoff draw) / Fintype.card game.Draw

/-- Uniform expectation preserves pointwise payoff inequalities. -/
theorem Game.average_mono (game : Game) {left right : game.Draw → ℝ}
    (hle : ∀ draw, left draw ≤ right draw) : game.average left ≤ game.average right := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun draw _ => hle draw) (by positivity)

/-- The expectation of a constant equals that constant. -/
@[simp] theorem Game.average_const (game : Game) (value : ℝ) :
    game.average (fun _ => value) = value := by
  have hcount : (Fintype.card game.Draw : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card game.Draw ≠ 0)
  simp [Game.average, hcount]

/-- An individual feasible share is bounded above by the size of the pie. -/
theorem Game.Offer.share_le_one {game : Game} (offer : game.Offer) (player : game.Player) :
    offer.val player ≤ 1 := by
  exact (Finset.single_le_sum (fun other _ => offer.property.1 other)
    (Finset.mem_univ player)).trans offer.property.2

/-- The public ballot contains a value only for legislators who have voted. -/
abbrev Game.Ballot (game : Game) := game.Player → Option Bool

/-- The members who have cast a yes vote. -/
def Game.yesVoters (game : Game) (ballot : game.Ballot) : Finset game.Player :=
  Finset.univ.filter fun player => ballot player = some true

/-- A proposal is adopted when its ballot reaches the quota. -/
def Game.Passes (game : Game) (ballot : game.Ballot) : Prop :=
  game.quota ≤ (game.yesVoters ballot).card

instance (game : Game) (ballot : game.Ballot) : Decidable (game.Passes ballot) := by
  unfold Game.Passes
  infer_instance

/-- Additional yes votes preserve adoption. -/
theorem Game.passes_of_yes_subset (game : Game) {first second : game.Ballot}
    (hyes : ∀ player, first player = some true → second player = some true)
    (hpass : game.Passes first) : game.Passes second := by
  apply hpass.trans (Finset.card_le_card _)
  intro player hplayer
  simp only [Game.yesVoters, Finset.mem_filter, Finset.mem_univ, true_and] at hplayer ⊢
  exact hyes player hplayer

/-- The full record of a completed round, including the chance draw players can remember.
The public proposer is obtained from the first position of the draw. -/
structure Round (game : Game) where
  draw : game.Draw
  offer : game.Offer
  ballot : game.Ballot

/-- Histories in the full-information extension, with the most recent round first. -/
abbrev History (game : Game) := List (Round game)

/-- Adoption pays the offered share. Rejection pays discounted continuation. -/
def Round.payoff {game : Game} (round : Round game) (player : game.Player)
    (continuation : ℝ) : ℝ :=
  if game.Passes round.ballot then round.offer.val player else game.delta * continuation

/-- A higher continuation value weakly raises the value of a fixed round. -/
theorem Round.payoff_mono {game : Game} (round : Round game) (player : game.Player)
    {left right : ℝ} (hle : left ≤ right) :
    round.payoff player left ≤ round.payoff player right := by
  unfold payoff
  split
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_left hle game.delta_nonneg

/-- A profile supplies a feasible proposal and a history-dependent vote at each node. -/
structure Profile (game : Game) where
  offer : History game → game.Draw → game.Offer
  vote : History game → game.Draw → game.Offer → game.Ballot → game.Player → Bool

/-- Complete voting, revealing each vote before the next member acts. -/
def Profile.collectVotes {game : Game} (profile : Profile game) (history : History game)
    (draw : game.Draw) (offer : game.Offer) :
    List game.Player → game.Ballot → game.Ballot
  | [], ballot => ballot
  | voter :: remaining, ballot =>
    collectVotes profile history draw offer remaining
      (Function.update ballot voter (some (profile.vote history draw offer ballot voter)))

/-- Continue an arbitrary proposal after the public prefix of a vote. -/
def Profile.votingRound {game : Game} (profile : Profile game) (history : History game)
    (draw : game.Draw) (offer : game.Offer) (remaining : List game.Player)
    (ballot : game.Ballot) : Round game :=
  ⟨draw, offer, profile.collectVotes history draw offer remaining ballot⟩

/-- Begin voting with an empty ballot and proceed in the order of the player labels. -/
def Profile.playRound {game : Game} (profile : Profile game) (history : History game)
    (draw : game.Draw) : Round game :=
  profile.votingRound history draw (profile.offer history draw) (List.finRange game.n)
    (fun _ => none)

/-- A unilateral deviation can change every decision made by one player, at any history. -/
def Profile.DeviatesOnly {game : Game} (deviation baseline : Profile game)
    (player : game.Player) : Prop :=
  (∀ history draw, game.proposer draw ≠ player →
    deviation.offer history draw = baseline.offer history draw) ∧
  ∀ history draw offer ballot voter, voter ≠ player →
    deviation.vote history draw offer ballot voter = baseline.vote history draw offer ballot voter

/-- The expected discounted payoff from agreements reached within the given horizon. -/
def Profile.truncatedPayoff {game : Game} (profile : Profile game) (player : game.Player) :
    ℕ → History game → ℝ
  | 0, _ => 0
  | horizon + 1, history => game.average fun draw =>
    let round := profile.playRound history draw
    round.payoff player (truncatedPayoff profile player horizon (round :: history))

/-- The expected discounted payoff is bounded by the pie at each finite horizon. -/
theorem Profile.truncatedPayoff_le_one {game : Game} (profile : Profile game)
    (player : game.Player) (horizon : ℕ) (history : History game) :
    profile.truncatedPayoff player horizon history ≤ 1 := by
  induction horizon generalizing history with
  | zero => norm_num [truncatedPayoff]
  | succ horizon ih =>
    rw [truncatedPayoff, ← game.average_const 1]
    apply game.average_mono
    intro draw
    let round := profile.playRound history draw
    change round.payoff player (profile.truncatedPayoff player horizon (round :: history)) ≤ 1
    unfold Round.payoff
    split
    · exact round.offer.share_le_one player
    · calc
        _ ≤ game.delta * 1 := mul_le_mul_of_nonneg_left (ih _) game.delta_nonneg
        _ ≤ 1 := by simpa using game.delta_le_one

/-- Truncation payoffs are nonnegative because offers and discount factors are nonnegative. -/
theorem Profile.truncatedPayoff_nonneg {game : Game} (profile : Profile game)
    (player : game.Player) (horizon : ℕ) (history : History game) :
    0 ≤ profile.truncatedPayoff player horizon history := by
  induction horizon generalizing history with
  | zero => exact le_rfl
  | succ horizon ih =>
    rw [truncatedPayoff, ← game.average_const 0]
    apply game.average_mono
    intro draw
    let round := profile.playRound history draw
    change 0 ≤ round.payoff player (profile.truncatedPayoff player horizon (round :: history))
    unfold Round.payoff
    split
    · exact round.offer.property.1 player
    · exact mul_nonneg game.delta_nonneg (ih _)

/-- Extending the horizon only adds possible agreements with nonnegative payoffs. -/
theorem Profile.truncatedPayoff_monotone {game : Game} (profile : Profile game)
    (player : game.Player) (history : History game) :
    Monotone fun horizon => profile.truncatedPayoff player horizon history := by
  apply monotone_nat_of_le_succ
  intro horizon
  induction horizon generalizing history with
  | zero => exact profile.truncatedPayoff_nonneg player 1 history
  | succ horizon ih =>
    rw [truncatedPayoff, truncatedPayoff]
    apply game.average_mono
    intro draw
    exact (profile.playRound history draw).payoff_mono player (ih _)

/-- The infinite-horizon value is the supremum of the bounded increasing truncation payoffs.
A play that never agrees contributes zero, including when the discount factor is one. -/
def Profile.value {game : Game} (profile : Profile game) (player : game.Player)
    (history : History game) : ℝ :=
  ⨆ horizon : ℕ, profile.truncatedPayoff player horizon history

/-- The finite-horizon expectations converge to the value used in the infinite game. -/
theorem Profile.tendsto_truncatedPayoff {game : Game} (profile : Profile game)
    (player : game.Player) (history : History game) :
    Filter.Tendsto (fun horizon => profile.truncatedPayoff player horizon history)
      Filter.atTop (nhds (profile.value player history)) :=
  tendsto_atTop_ciSup (profile.truncatedPayoff_monotone player history)
    ⟨1, fun _ ⟨horizon, heq⟩ => heq ▸ profile.truncatedPayoff_le_one player horizon history⟩

/-- Evaluate a round at the infinite-horizon continuation induced by a profile. -/
def Profile.roundValue {game : Game} (profile : Profile game) (history : History game)
    (round : Round game) (player : game.Player) : ℝ :=
  round.payoff player (profile.value player (round :: history))

/-- The unilateral-deviation conditions at each stage of the closed-rule game. The voting
condition covers any fixed public prefix and remaining voters, including histories off path. -/
structure IsSubgamePerfect {game : Game} (profile : Profile game) : Prop where
  beforeRecognition : ∀ (player : game.Player) (deviation : Profile game),
    deviation.DeviatesOnly profile player →
    ∀ history, deviation.value player history ≤ profile.value player history
  afterRecognition : ∀ (player : game.Player) (deviation : Profile game),
    deviation.DeviatesOnly profile player →
    ∀ history draw, deviation.roundValue history (deviation.playRound history draw) player ≤
      profile.roundValue history (profile.playRound history draw) player
  duringVoting : ∀ (player : game.Player) (deviation : Profile game),
    deviation.DeviatesOnly profile player →
    ∀ history draw offer remaining ballot,
      deviation.roundValue history
        (deviation.votingRound history draw offer remaining ballot) player ≤
      profile.roundValue history (profile.votingRound history draw offer remaining ballot) player

open MeasureTheory

private theorem integral_le_payoff_bound {Seed : Type*} [MeasurableSpace Seed]
    (law : Measure Seed) [IsProbabilityMeasure law] {payoff : Seed → ℝ} {bound : ℝ}
    (hintegrable : Integrable payoff law) (hbound : ∀ seed, payoff seed ≤ bound) :
    (∫ seed, payoff seed ∂law) ≤ bound := by
  calc
    _ ≤ ∫ _ : Seed, bound ∂law := integral_mono hintegrable (integrable_const bound) hbound
    _ = bound := by simp

/-- A randomized unilateral deviation is evaluated as a lottery over contingent plans.
Every such lottery with an integrable payoff obeys the same bound in each subgame. -/
theorem IsSubgamePerfect.mixed_unilateral {game : Game} {profile : Profile game}
    (hspe : IsSubgamePerfect profile) {Seed : Type*} [MeasurableSpace Seed]
    (law : Measure Seed) [IsProbabilityMeasure law] (player : game.Player)
    (deviation : Seed → Profile game)
    (hdev : ∀ seed, (deviation seed).DeviatesOnly profile player) :
    (∀ history, Integrable (fun seed => (deviation seed).value player history) law →
      (∫ seed, (deviation seed).value player history ∂law) ≤ profile.value player history) ∧
    (∀ history draw, Integrable (fun seed =>
      (deviation seed).roundValue history ((deviation seed).playRound history draw) player) law →
      (∫ seed, (deviation seed).roundValue history ((deviation seed).playRound history draw)
        player ∂law) ≤ profile.roundValue history (profile.playRound history draw) player) ∧
    ∀ history draw offer remaining ballot,
      Integrable (fun seed => (deviation seed).roundValue history
        ((deviation seed).votingRound history draw offer remaining ballot) player) law →
      (∫ seed, (deviation seed).roundValue history
        ((deviation seed).votingRound history draw offer remaining ballot) player ∂law) ≤
      profile.roundValue history
        (profile.votingRound history draw offer remaining ballot) player := by
  refine ⟨?_, ?_, ?_⟩
  · intro history hintegrable
    exact integral_le_payoff_bound law hintegrable fun seed =>
      hspe.beforeRecognition player (deviation seed) (hdev seed) history
  · intro history draw hintegrable
    exact integral_le_payoff_bound law hintegrable fun seed =>
      hspe.afterRecognition player (deviation seed) (hdev seed) history draw
  · intro history draw offer remaining ballot hintegrable
    exact integral_le_payoff_bound law hintegrable fun seed =>
      hspe.duringVoting player (deviation seed) (hdev seed) history draw offer remaining ballot

end

end Bargaining.BaronFerejohn
