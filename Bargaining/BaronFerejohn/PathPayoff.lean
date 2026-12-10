import Bargaining.BaronFerejohn.Basic

/-!
# Expected payoffs under independent round draws

A finite prefix of the product measure has the finite product law. This identifies
the expectations on paths with recursive uniform averaging at every horizon.
Dominated convergence then identifies the full path expectation with the supremum
of those averages, including at discount factor one.
-/

namespace Bargaining.BaronFerejohn

open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

noncomputable section

/-- A round either pays an approved share of the unit pie or supplies the state
from which play resumes after rejection. The state may retain the full history. -/
structure PathModel (Draw State : Type*) where
  discount : ℝ
  discount_nonneg : 0 ≤ discount
  discount_le_one : discount ≤ 1
  play : State → Draw → Set.Icc (0 : ℝ) 1 ⊕ State

namespace PathModel

variable {Draw State : Type*}

/-- The uniform law of one round draw. -/
def drawLaw (Draw : Type*) [Fintype Draw] [Nonempty Draw] [MeasurableSpace Draw] :
    Measure Draw :=
  (PMF.uniformOfFintype Draw).toMeasure

instance (Draw : Type*) [Fintype Draw] [Nonempty Draw] [MeasurableSpace Draw] :
    IsProbabilityMeasure (drawLaw Draw) :=
  inferInstanceAs (IsProbabilityMeasure (PMF.uniformOfFintype Draw).toMeasure)

/-- The law of a sequence of fresh independent uniform draws. -/
def pathLaw (Draw : Type*) [Fintype Draw] [Nonempty Draw] [MeasurableSpace Draw] :
    Measure (ℕ → Draw) :=
  Measure.infinitePi fun _ => drawLaw Draw

instance (Draw : Type*) [Fintype Draw] [Nonempty Draw] [MeasurableSpace Draw] :
    IsProbabilityMeasure (pathLaw Draw) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => drawLaw Draw))

private def drawPrefix (horizon : ℕ) (draws : ℕ → Draw) (round : Fin horizon) : Draw :=
  draws round.val

private def prefixEquiv (horizon : ℕ) : ↥(Finset.range horizon) ≃ Fin horizon where
  toFun index := ⟨index.val, Finset.mem_range.mp index.property⟩
  invFun index := ⟨index.val, Finset.mem_range.mpr index.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem measurable_drawPrefix [MeasurableSpace Draw] (horizon : ℕ) :
    Measurable (drawPrefix (Draw := Draw) horizon) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

section Measures

variable [Fintype Draw] [Nonempty Draw] [MeasurableSpace Draw]

/-- A length-`horizon` prefix has the product law of that many fresh draws. -/
private theorem map_prefix (horizon : ℕ) :
    (pathLaw Draw).map (drawPrefix horizon) =
      Measure.pi fun _ : Fin horizon => drawLaw Draw := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin horizon => Draw) (prefixEquiv horizon)
  have hprefix :
      drawPrefix (Draw := Draw) horizon = e ∘ (Finset.range horizon).restrict := by
    funext draws index
    rfl
  have hreindex :=
    Measure.infinitePi_map_piCongrLeft (fun _ : Fin horizon => drawLaw Draw) (prefixEquiv horizon)
  simp_rw [Measure.infinitePi_eq_pi] at hreindex
  rw [hprefix, ← Measure.map_map e.measurable (Finset.measurable_restrict _), pathLaw,
    Measure.infinitePi_map_restrict]
  exact hreindex

variable [MeasurableSingletonClass Draw]

/-- Integrating against the uniform round law gives the equal-weight average. -/
theorem integral_drawLaw (payoff : Draw → ℝ) :
    (∫ draw, payoff draw ∂drawLaw Draw) = (∑ draw, payoff draw) / Fintype.card Draw := by
  simp only [drawLaw, PMF.integral_eq_sum, PMF.uniformOfFintype_apply,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [Finset.sum_mul]

end Measures

variable (model : PathModel Draw State)

/-- Evaluate the approved share or discount the value of the next state. -/
def roundPayoff (result : Set.Icc (0 : ℝ) 1 ⊕ State) (continuation : State → ℝ) : ℝ :=
  match result with
  | .inl share => share.val
  | .inr next => model.discount * continuation next

/-- Discounted payoff determined by a finite prefix of the round draws. -/
def prefixPayoff : (horizon : ℕ) → State → (Fin horizon → Draw) → ℝ
  | 0, _, _ => 0
  | horizon + 1, state, draws => model.roundPayoff (model.play state (draws 0))
      (fun next => prefixPayoff horizon next (Fin.tail draws))

/-- Payoff on a path, assigning zero whenever the horizon ends before any agreement. -/
def truncatedPayoff (horizon : ℕ) (state : State) (draws : ℕ → Draw) : ℝ :=
  model.prefixPayoff horizon state (drawPrefix horizon draws)

private theorem truncatedPayoff_succ (horizon : ℕ) (state : State) (draws : ℕ → Draw) :
    model.truncatedPayoff (horizon + 1) state draws =
      model.roundPayoff (model.play state (draws 0))
        (fun next => model.truncatedPayoff horizon next (fun round => draws (round + 1))) := rfl

/-- I.i.d. uniform expectation computed by averaging at each round before continuation. -/
def truncatedExpectation [Fintype Draw] : ℕ → State → ℝ
  | 0, _ => 0
  | horizon + 1, state =>
    (∑ draw, model.roundPayoff (model.play state draw) (truncatedExpectation horizon)) /
      Fintype.card Draw

section FiniteExpectation

variable [Fintype Draw] [Nonempty Draw] [MeasurableSpace Draw] [MeasurableSingletonClass Draw]

private theorem integral_prefixPayoff (horizon : ℕ) (state : State) :
    (∫ draws, model.prefixPayoff horizon state draws
      ∂Measure.pi (fun _ : Fin horizon => drawLaw Draw)) =
      model.truncatedExpectation horizon state := by
  induction horizon generalizing state with
  | zero => simp [prefixPayoff, truncatedExpectation]
  | succ horizon ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (horizon + 1) => Draw) 0
    let payoff : Draw × (Fin horizon → Draw) → ℝ := fun pair =>
      model.roundPayoff (model.play state pair.1)
        (fun next => model.prefixPayoff horizon next pair.2)
    have heq (draws : Fin (horizon + 1) → Draw) :
        model.prefixPayoff (horizon + 1) state draws = payoff (e draws) := by
      simp [e, payoff, prefixPayoff, MeasurableEquiv.piFinSuccAbove]
    have hsplit :
        (∫ draws, payoff (e draws) ∂Measure.pi (fun _ : Fin (horizon + 1) => drawLaw Draw)) =
          ∫ pair, payoff pair
            ∂(drawLaw Draw).prod (Measure.pi fun _ : Fin horizon => drawLaw Draw) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (horizon + 1) => drawLaw Draw)
        0).integral_comp e.measurableEmbedding payoff
    simp_rw [heq]
    rw [hsplit, integral_prod payoff Integrable.of_finite]
    have hinner (draw : Draw) :
        (∫ draws, payoff (draw, draws) ∂Measure.pi (fun _ : Fin horizon => drawLaw Draw)) =
          model.roundPayoff (model.play state draw) (model.truncatedExpectation horizon) := by
      simp only [payoff]
      cases hplay : model.play state draw with
      | inl share => simp [roundPayoff]
      | inr next =>
        simpa only [roundPayoff, integral_const_mul] using
          congrArg (fun value => model.discount * value) (ih next)
    simp_rw [hinner]
    exact integral_drawLaw _

/-- At every finite horizon, the path expectation agrees with recursive averaging. -/
theorem integral_truncatedPayoff (horizon : ℕ) (state : State) :
    (∫ draws, model.truncatedPayoff horizon state draws ∂pathLaw Draw) =
      model.truncatedExpectation horizon state := by
  have hmeas : Measurable (model.prefixPayoff horizon state) := measurable_of_countable _
  simp_rw [truncatedPayoff, ← integral_map (measurable_drawPrefix horizon).aemeasurable
    hmeas.aestronglyMeasurable]
  rw [map_prefix]
  exact model.integral_prefixPayoff horizon state

end FiniteExpectation

/-- Every realized truncated payoff lies between zero and the size of the pie. -/
theorem truncatedPayoff_mem_Icc (horizon : ℕ) (state : State) (draws : ℕ → Draw) :
    model.truncatedPayoff horizon state draws ∈ Set.Icc (0 : ℝ) 1 := by
  induction horizon generalizing state draws with
  | zero => simp [truncatedPayoff, prefixPayoff]
  | succ horizon ih =>
    rw [model.truncatedPayoff_succ]
    cases hplay : model.play state (draws 0) with
    | inl share => exact share.property
    | inr next =>
      have h := ih next (fun round => draws (round + 1))
      exact ⟨mul_nonneg model.discount_nonneg h.1,
        (mul_le_mul_of_nonneg_left h.2 model.discount_nonneg).trans (by
          simpa using model.discount_le_one)⟩

private theorem bddAbove_truncatedPayoff (state : State) (draws : ℕ → Draw) :
    BddAbove (Set.range (fun horizon => model.truncatedPayoff horizon state draws)) :=
  ⟨1, fun _ ⟨horizon, heq⟩ => heq ▸ (model.truncatedPayoff_mem_Icc horizon state draws).2⟩

/-- Extending a path horizon can only add a nonnegative agreement payoff. -/
theorem truncatedPayoff_monotone (state : State) (draws : ℕ → Draw) :
    Monotone fun horizon => model.truncatedPayoff horizon state draws := by
  apply monotone_nat_of_le_succ
  intro horizon
  induction horizon generalizing state draws with
  | zero => exact (model.truncatedPayoff_mem_Icc 1 state draws).1
  | succ horizon ih =>
    rw [model.truncatedPayoff_succ (horizon + 1), model.truncatedPayoff_succ horizon]
    cases hplay : model.play state (draws 0) with
    | inl share => exact le_rfl
    | inr next => exact mul_le_mul_of_nonneg_left (ih next _) model.discount_nonneg

/-- Payoff on an infinite path, obtained by extending the finite horizon. -/
def payoff (state : State) (draws : ℕ → Draw) : ℝ :=
  ⨆ horizon : ℕ, model.truncatedPayoff horizon state draws

/-- An agreement is reached with the specified share after precisely the given number
of rejected rounds. -/
def agreesAt : ℕ → State → (ℕ → Draw) → Set.Icc (0 : ℝ) 1 → Prop
  | 0, state, draws, share => model.play state (draws 0) = .inl share
  | time + 1, state, draws, share =>
    ∃ next, model.play state (draws 0) = .inr next ∧
      agreesAt time next (fun round => draws (round + 1)) share

/-- Truncating a path containing an agreement pays its discounted share exactly when
the approval round belongs to the horizon. -/
theorem truncatedPayoff_of_agreesAt {time : ℕ} {state : State} {draws : ℕ → Draw}
    {share : Set.Icc (0 : ℝ) 1} (hagrees : model.agreesAt time state draws share) (horizon : ℕ) :
    model.truncatedPayoff horizon state draws =
      if time < horizon then model.discount ^ time * share.val else 0 := by
  induction time generalizing state draws horizon with
  | zero =>
    cases horizon with
    | zero => simp [truncatedPayoff, prefixPayoff]
    | succ horizon =>
      change model.play state (draws 0) = .inl share at hagrees
      simp [model.truncatedPayoff_succ, roundPayoff, hagrees]
  | succ time ih =>
    rcases hagrees with ⟨next, hplay, hnext⟩
    cases horizon with
    | zero => simp [truncatedPayoff, prefixPayoff]
    | succ horizon =>
      rw [model.truncatedPayoff_succ, hplay]
      simp only [roundPayoff, ih hnext, Nat.succ_lt_succ_iff, pow_succ']
      split <;> simp_all [mul_assoc]

/-- An approved share is discounted once per rejection before its approval. -/
theorem payoff_of_agreesAt {time : ℕ} {state : State} {draws : ℕ → Draw}
    {share : Set.Icc (0 : ℝ) 1} (h : model.agreesAt time state draws share) :
    model.payoff state draws = model.discount ^ time * share.val := by
  apply le_antisymm
  · apply ciSup_le
    intro horizon
    rw [model.truncatedPayoff_of_agreesAt h]
    split
    · exact le_rfl
    · exact mul_nonneg (pow_nonneg model.discount_nonneg _) share.property.1
  · have hle := le_ciSup (model.bddAbove_truncatedPayoff state draws) (time + 1)
    rw [model.truncatedPayoff_of_agreesAt h, if_pos (Nat.lt_succ_self time)] at hle
    exact hle

private theorem truncatedPayoff_of_no_agreement {state : State} {draws : ℕ → Draw}
    (h : ∀ time share, ¬ model.agreesAt time state draws share) (horizon : ℕ) :
    model.truncatedPayoff horizon state draws = 0 := by
  induction horizon generalizing state draws with
  | zero => rfl
  | succ horizon ih =>
    rw [model.truncatedPayoff_succ]
    cases hplay : model.play state (draws 0) with
    | inl share => exact (h 0 share hplay).elim
    | inr next =>
      have hnext time share (hagreement : model.agreesAt time next
          (fun round => draws (round + 1)) share) : False :=
        h (time + 1) share ⟨next, hplay, hagreement⟩
      simp [roundPayoff, ih hnext]

/-- Permanent disagreement has payoff zero for every permitted discount factor. -/
theorem payoff_of_no_agreement {state : State} {draws : ℕ → Draw}
    (h : ∀ time share, ¬ model.agreesAt time state draws share) :
    model.payoff state draws = 0 := by
  simp only [payoff, model.truncatedPayoff_of_no_agreement h, ciSup_const]

section InfiniteExpectation

variable [MeasurableSpace Draw] [MeasurableSingletonClass Draw]

section

variable [Finite Draw]

/-- A finite-horizon path payoff is measurable because it factors through a finite prefix. -/
theorem measurable_truncatedPayoff (horizon : ℕ) (state : State) :
    Measurable (model.truncatedPayoff horizon state) :=
  (measurable_of_countable _).comp (measurable_drawPrefix horizon)

/-- The pointwise supremum of the truncations is measurable. -/
theorem measurable_payoff (state : State) : Measurable (model.payoff state) :=
  Measurable.iSup fun horizon => model.measurable_truncatedPayoff horizon state

end

variable [Fintype Draw] [Nonempty Draw]

/-- Every realized truncation is integrable under the path law. -/
theorem integrable_truncatedPayoff (horizon : ℕ) (state : State) :
    Integrable (model.truncatedPayoff horizon state) (pathLaw Draw) := by
  refine (integrable_const (1 : ℝ)).mono'
    (model.measurable_truncatedPayoff horizon state).aestronglyMeasurable ?_
  exact ae_of_all _ fun draws => by
    have hbound := model.truncatedPayoff_mem_Icc horizon state draws
    simpa [Real.norm_eq_abs, abs_of_nonneg hbound.1] using hbound.2

/-- The path payoff is integrable under the product probability measure. -/
theorem integrable_payoff (state : State) : Integrable (model.payoff state) (pathLaw Draw) := by
  refine (integrable_const (1 : ℝ)).mono' (model.measurable_payoff state).aestronglyMeasurable ?_
  exact ae_of_all _ fun draws => by
    have hnonneg : 0 ≤ model.payoff state draws :=
      ((model.truncatedPayoff_mem_Icc 0 state draws).1).trans
        (le_ciSup (model.bddAbove_truncatedPayoff state draws) 0)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact ciSup_le fun horizon => (model.truncatedPayoff_mem_Icc horizon state draws).2

/-- The truncated expectations converge to the integral of the realized path payoff. -/
theorem tendsto_truncatedExpectation (state : State) :
    Tendsto (fun horizon => model.truncatedExpectation horizon state) atTop
      (𝓝 (∫ draws, model.payoff state draws ∂pathLaw Draw)) := by
  simp_rw [← model.integral_truncatedPayoff]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun horizon => (model.measurable_truncatedPayoff horizon state).aestronglyMeasurable)
    (integrable_const _) (fun horizon => ae_of_all _ ?_) (ae_of_all _ ?_)
  · intro draws
    have hbound := model.truncatedPayoff_mem_Icc horizon state draws
    simpa [Real.norm_eq_abs, abs_of_nonneg hbound.1] using hbound.2
  · intro draws
    exact tendsto_atTop_ciSup (model.truncatedPayoff_monotone state draws)
      (model.bddAbove_truncatedPayoff state draws)

/-- The expected path payoff is the supremum of the recursive truncated expectations. -/
theorem integral_payoff (state : State) :
    (∫ draws, model.payoff state draws ∂pathLaw Draw) =
      ⨆ horizon : ℕ, model.truncatedExpectation horizon state := by
  have hmono : Monotone fun horizon => model.truncatedExpectation horizon state := by
    intro horizon next hle
    simp_rw [← model.integral_truncatedPayoff]
    exact integral_mono (model.integrable_truncatedPayoff horizon state)
      (model.integrable_truncatedPayoff next state)
      (fun draws => model.truncatedPayoff_monotone state draws hle)
  have hbdd : BddAbove (Set.range fun horizon => model.truncatedExpectation horizon state) := by
    use 1
    rintro _ ⟨horizon, rfl⟩
    change model.truncatedExpectation horizon state ≤ 1
    rw [← model.integral_truncatedPayoff]
    calc
      _ ≤ ∫ _ : ℕ → Draw, (1 : ℝ) ∂pathLaw Draw := by
        exact integral_mono (model.integrable_truncatedPayoff horizon state) (integrable_const _)
          (fun draws => (model.truncatedPayoff_mem_Icc horizon state draws).2)
      _ = 1 := by simp
  exact tendsto_nhds_unique (model.tendsto_truncatedExpectation state)
    (tendsto_atTop_ciSup hmono hbdd)

end InfiniteExpectation
end PathModel

/-- Permutations of a finite roster carry the discrete sigma algebra. -/
scoped instance (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

scoped instance (n : ℕ) : MeasurableSingletonClass (Equiv.Perm (Fin n)) where
  measurableSet_singleton _ := MeasurableSpace.measurableSet_top

/-- The probability law of the full-information game's round draws. -/
def Game.pathLaw (game : Game) : Measure (ℕ → game.Draw) :=
  PathModel.pathLaw game.Draw

instance (game : Game) : IsProbabilityMeasure game.pathLaw :=
  inferInstanceAs (IsProbabilityMeasure (PathModel.pathLaw game.Draw))

namespace Profile

variable {game : Game} (profile : Profile game)

/-- Evaluate a player's share after approval, or retain the round in the history after rejection. -/
@[simps play]
def pathModel (player : game.Player) : PathModel game.Draw (History game) where
  discount := game.delta
  discount_nonneg := game.delta_nonneg
  discount_le_one := game.delta_le_one
  play history draw :=
    let round := profile.playRound history draw
    if game.Passes round.ballot then
      .inl ⟨round.offer.val player, round.offer.property.1 player, round.offer.share_le_one player⟩
    else
      .inr (round :: history)

/-- Discounted payoff along a particular sequence of round draws. -/
def pathPayoff (player : game.Player) (history : History game) (draws : ℕ → game.Draw) : ℝ :=
  (profile.pathModel player).payoff history draws

/-- The realized payoff of any profile is integrable under the independent draws. -/
theorem integrable_pathPayoff (player : game.Player) (history : History game) :
    Integrable (profile.pathPayoff player history) game.pathLaw :=
  (profile.pathModel player).integrable_payoff history

/-- Realized payoff along a particular sequence, counting only approvals within the horizon. -/
def truncatedPathPayoff (player : game.Player) (horizon : ℕ) (history : History game)
    (draws : ℕ → game.Draw) : ℝ :=
  (profile.pathModel player).truncatedPayoff horizon history draws

/-- Recursive averaging for the path model recovers the game's existing truncation. -/
theorem truncatedExpectation_pathModel (player : game.Player) (horizon : ℕ)
    (history : History game) :
    (profile.pathModel player).truncatedExpectation horizon history =
      profile.truncatedPayoff player horizon history := by
  induction horizon generalizing history with
  | zero => rfl
  | succ horizon ih =>
    rw [PathModel.truncatedExpectation, Profile.truncatedPayoff, Game.average]
    congr 1
    apply Finset.sum_congr rfl
    intro draw _
    simp only [profile.pathModel_play, Round.payoff]
    split
    · simp [PathModel.roundPayoff]
    · simp only [PathModel.roundPayoff, ih]
      rfl

/-- Integrating the finite path payoff gives the expected truncation used in the game. -/
theorem integral_truncatedPathPayoff (player : game.Player) (horizon : ℕ)
    (history : History game) :
    (∫ draws, profile.truncatedPathPayoff player horizon history draws ∂game.pathLaw) =
      profile.truncatedPayoff player horizon history := by
  simp_rw [truncatedPathPayoff, Game.pathLaw, PathModel.integral_truncatedPayoff,
    profile.truncatedExpectation_pathModel]

/-- The existing value is the expected discounted payoff on the product space of round draws. -/
theorem value_eq_integral_pathPayoff (player : game.Player) (history : History game) :
    profile.value player history =
      ∫ draws, profile.pathPayoff player history draws ∂game.pathLaw := by
  have h := (profile.pathModel player).integral_payoff history
  simpa only [pathPayoff, Game.pathLaw, profile.truncatedExpectation_pathModel, Profile.value]
    using h.symm

/-- The offer is approved after exactly the given number of rejected rounds. -/
def approvesAfter : ℕ → History game → (ℕ → game.Draw) → game.Offer → Prop
  | 0, history, draws, offer =>
    let round := profile.playRound history (draws 0)
    game.Passes round.ballot ∧ round.offer = offer
  | time + 1, history, draws, offer =>
    let round := profile.playRound history (draws 0)
    ¬ game.Passes round.ballot ∧
      approvesAfter time (round :: history) (fun index => draws (index + 1)) offer

private theorem agreesAt_pathModel_iff (player : game.Player) (time : ℕ) (history : History game)
    (draws : ℕ → game.Draw) (share : Set.Icc (0 : ℝ) 1) :
    (profile.pathModel player).agreesAt time history draws share ↔
      ∃ offer, profile.approvesAfter time history draws offer ∧ offer.val player = share.val := by
  induction time generalizing history draws with
  | zero =>
    simp only [PathModel.agreesAt, approvesAfter, profile.pathModel_play]
    split
    · simp_all [Subtype.ext_iff]
    · simp_all
  | succ time ih =>
    simp only [PathModel.agreesAt, approvesAfter, profile.pathModel_play]
    split <;> simp_all

/-- If an offer is approved after `time` rejections, player `i` receives its share
multiplied by the discount factor raised to `time`. -/
theorem pathPayoff_of_approvesAfter (player : game.Player) {time : ℕ} {history : History game}
    {draws : ℕ → game.Draw} {offer : game.Offer}
    (h : profile.approvesAfter time history draws offer) :
    profile.pathPayoff player history draws = game.delta ^ time * offer.val player := by
  let share : Set.Icc (0 : ℝ) 1 :=
    ⟨offer.val player, offer.property.1 player, offer.share_le_one player⟩
  have hagrees := (profile.agreesAt_pathModel_iff player time history draws share).2 ⟨offer, h, rfl⟩
  exact (profile.pathModel player).payoff_of_agreesAt hagrees

/-- If no round approves an offer, every player receives zero, also at discount factor one. -/
theorem pathPayoff_of_no_approval (player : game.Player) {history : History game}
    {draws : ℕ → game.Draw} (h : ∀ time offer, ¬ profile.approvesAfter time history draws offer) :
    profile.pathPayoff player history draws = 0 := by
  apply (profile.pathModel player).payoff_of_no_agreement
  intro time share hagrees
  obtain ⟨offer, happroves, _⟩ :=
    (profile.agreesAt_pathModel_iff player time history draws share).1 hagrees
  exact h time offer happroves

end Profile

end
end Bargaining.BaronFerejohn
