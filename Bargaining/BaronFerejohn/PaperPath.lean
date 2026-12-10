import Bargaining.BaronFerejohn.PaperGame
import Bargaining.BaronFerejohn.PathPayoff

/-!
# Expected payoffs on public recognition paths

The pure public game can be evaluated directly using independent draws of a
legislator. Projecting a permutation path to its first player in each round preserves
every pure realization and sends the permutation path law to this public law.

In the private proposal implementation the same permutation path law encodes
recognition and the conditional proposal draw, and the state keeps only public history.
-/

namespace Bargaining.BaronFerejohn

open MeasureTheory
open scoped BigOperators

noncomputable section

private theorem Game.players_nonempty (game : Game) : Nonempty game.Player :=
  ⟨game.proposer 1⟩

/-- A uniform draw of one recognized legislator. -/
def Game.publicDrawLaw (game : Game) : Measure game.Player :=
  letI := game.players_nonempty
  PathModel.drawLaw game.Player

instance (game : Game) : IsProbabilityMeasure game.publicDrawLaw := by
  letI := game.players_nonempty
  exact inferInstanceAs (IsProbabilityMeasure (PathModel.drawLaw game.Player))

/-- The product law of independent uniform public recognition. -/
def Game.publicPathLaw (game : Game) : Measure (ℕ → game.Player) :=
  letI := game.players_nonempty
  PathModel.pathLaw game.Player

instance (game : Game) : IsProbabilityMeasure game.publicPathLaw := by
  letI := game.players_nonempty
  exact inferInstanceAs (IsProbabilityMeasure (PathModel.pathLaw game.Player))

private theorem Game.drawLaw_map_proposer (game : Game) :
    (PathModel.drawLaw game.Draw).map game.proposer = game.publicDrawLaw := by
  letI := game.players_nonempty
  apply ext_iff_measureReal_singleton.mpr
  intro proposer
  rw [← integral_indicator_one (measurableSet_singleton proposer),
    ← integral_indicator_one (measurableSet_singleton proposer)]
  let indicator := ({proposer} : Set game.Player).indicator (fun _ => (1 : ℝ))
  have hmeas : Measurable indicator := measurable_of_countable _
  change (∫ player, indicator player ∂(PathModel.drawLaw game.Draw).map game.proposer) =
    ∫ player, indicator player ∂game.publicDrawLaw
  rw [integral_map (measurable_of_countable game.proposer).aemeasurable
    hmeas.aestronglyMeasurable, Game.publicDrawLaw,
    PathModel.integral_drawLaw, PathModel.integral_drawLaw]
  simpa only [Game.average, Game.recognitionAverage, Fintype.card_fin] using
    game.average_proposer indicator

/-- Observing the recognized player in each permutation draw gives the product law of
public recognition. -/
theorem Game.pathLaw_map_public (game : Game) :
    game.pathLaw.map (fun draws round => game.proposer (draws round)) = game.publicPathLaw := by
  letI := game.players_nonempty
  simp only [Game.pathLaw, Game.publicPathLaw, PathModel.pathLaw]
  rw [Measure.infinitePi_map_pi (μ := fun _ : ℕ => PathModel.drawLaw game.Draw)
    (f := fun _ : ℕ => game.proposer) (fun _ => measurable_of_countable _)]
  congr 1
  funext round
  exact game.drawLaw_map_proposer

private def PublicRound.pathResult {game : Game} (round : PublicRound game)
    (history : PublicHistory game) (player : game.Player) :
    Set.Icc (0 : ℝ) 1 ⊕ PublicHistory game :=
  if game.Passes round.ballot then
    .inl ⟨round.offer.val player, round.offer.property.1 player, round.offer.share_le_one player⟩
  else .inr (round :: history)

private theorem Profile.pathModel_play_project {game : Game} (profile : Profile game)
    (player : game.Player) (history : History game) (draw : game.Draw) :
    Sum.map id History.toPublic ((profile.pathModel player).play history draw) =
      (profile.playRound history draw).toPublic.pathResult history.toPublic player := by
  simp only [Profile.pathModel_play, PublicRound.pathResult, Round.toPublic]
  split <;> rfl

private theorem PathModel.truncatedPayoff_project
    {Draw PublicDraw State PublicState : Type*} (full : PathModel Draw State)
    (observed : PathModel PublicDraw PublicState)
    (drawMap : Draw → PublicDraw) (stateMap : State → PublicState)
    (hdiscount : full.discount = observed.discount)
    (hplay : ∀ state draw, Sum.map id stateMap (full.play state draw) =
      observed.play (stateMap state) (drawMap draw))
    (horizon : ℕ) (state : State) (draws : ℕ → Draw) :
    full.truncatedPayoff horizon state draws =
      observed.truncatedPayoff horizon (stateMap state) (fun round => drawMap (draws round)) := by
  induction horizon generalizing state draws with
  | zero => rfl
  | succ horizon ih =>
      change full.roundPayoff (full.play state (draws 0))
            (fun next => full.truncatedPayoff horizon next (fun round => draws (round + 1))) =
        observed.roundPayoff (observed.play (stateMap state) (drawMap (draws 0)))
          (fun next => observed.truncatedPayoff horizon next
            (fun round => drawMap (draws (round + 1))))
      rw [← hplay]
      cases full.play state (draws 0) <;> simp [PathModel.roundPayoff, hdiscount, ih]

/-- Follow a player's share, or keep the complete public round after rejection. -/
@[simps play]
def PureProfile.pathModel {game : Game} (profile : PureProfile game) (player : game.Player) :
    PathModel game.Player (PublicHistory game) where
  discount := game.delta
  discount_nonneg := game.delta_nonneg
  discount_le_one := game.delta_le_one
  play history proposer := (profile.playRound history proposer).pathResult history player

/-- The realized payoff given the sequence of public recognitions. -/
def PureProfile.pathPayoff {game : Game} (profile : PureProfile game) (player : game.Player)
    (history : PublicHistory game) (draws : ℕ → game.Player) : ℝ :=
  (profile.pathModel player).payoff history draws

/-- At each finite horizon, averaging over public recognition paths gives the game's recursion. -/
theorem PureProfile.truncatedExpectation_pathModel {game : Game} (profile : PureProfile game)
    (player : game.Player) (horizon : ℕ) (history : PublicHistory game) :
    (profile.pathModel player).truncatedExpectation horizon history =
      profile.truncatedPayoff player horizon history := by
  induction horizon generalizing history with
  | zero => rfl
  | succ horizon ih =>
      rw [PathModel.truncatedExpectation, PureProfile.truncatedPayoff, Game.recognitionAverage,
        Fintype.card_fin]
      congr 1
      apply Finset.sum_congr rfl
      intro proposer _
      simp only [profile.pathModel_play, PublicRound.pathResult, PublicRound.payoff]
      split
      · rfl
      · simp only [PathModel.roundPayoff, ih]
        rfl

/-- The expected payoff is the integral over public recognition paths. -/
theorem PureProfile.value_eq_integral_publicPayoff {game : Game} (profile : PureProfile game)
    (player : game.Player) (history : PublicHistory game) :
    profile.value player history =
      ∫ draws, profile.pathPayoff player history draws ∂game.publicPathLaw := by
  letI := game.players_nonempty
  simpa only [pathPayoff, Game.publicPathLaw, profile.truncatedExpectation_pathModel,
    PureProfile.value] using ((profile.pathModel player).integral_payoff history).symm

/-- For every path of permutation draws, the projected public path pays the same. -/
theorem PureProfile.pathPayoff_projection {game : Game} (profile : PureProfile game)
    (player : game.Player) (history : History game) (draws : ℕ → game.Draw) :
    profile.toFull.pathPayoff player history draws =
      profile.pathPayoff player history.toPublic (fun round => game.proposer (draws round)) := by
  have hplay (state : History game) (draw : game.Draw) :
      Sum.map id History.toPublic ((profile.toFull.pathModel player).play state draw) =
        (profile.pathModel player).play state.toPublic (game.proposer draw) := by
    rw [Profile.pathModel_play_project, profile.toFull_playRound]
    rfl
  simp only [Profile.pathPayoff, pathPayoff, PathModel.payoff]
  congr 1
  funext horizon
  exact PathModel.truncatedPayoff_project (profile.toFull.pathModel player)
    (profile.pathModel player) game.proposer History.toPublic rfl hplay horizon history draws

/-- The privately randomized proposer receives the paired public recognition and private
draw each round. The state after a rejection is still just the public history. -/
@[simps play]
def PrivateOfferProfile.pathModel {game : Game} (profile : PrivateOfferProfile game)
    (player : game.Player) : PathModel game.Draw (PublicHistory game) where
  discount := game.delta
  discount_nonneg := game.delta_nonneg
  discount_le_one := game.delta_le_one
  play history draw :=
    (profile.playRound history (game.proposer draw) ⟨draw, rfl⟩).pathResult history player

/-- The realized payoff under a path of public recognition and conditional private draws. -/
def PrivateOfferProfile.pathPayoff {game : Game} (profile : PrivateOfferProfile game)
    (player : game.Player) (history : PublicHistory game) (draws : ℕ → game.Draw) : ℝ :=
  (profile.pathModel player).payoff history draws

/-- Making the recorded state public preserves every private offer path payoff. -/
theorem PrivateOfferProfile.pathPayoff_projection {game : Game}
    (profile : PrivateOfferProfile game) (player : game.Player) (history : History game)
    (draws : ℕ → game.Draw) :
    profile.toFull.pathPayoff player history draws =
      profile.pathPayoff player history.toPublic draws := by
  have hplay (state : History game) (draw : game.Draw) :
      Sum.map id History.toPublic ((profile.toFull.pathModel player).play state draw) =
        (profile.pathModel player).play state.toPublic (id draw) := by
    rw [Profile.pathModel_play_project, profile.toFull_playRound]
    rfl
  simp only [Profile.pathPayoff, pathPayoff, PathModel.payoff]
  congr 1
  funext horizon
  exact PathModel.truncatedPayoff_project (profile.toFull.pathModel player)
    (profile.pathModel player) id History.toPublic rfl hplay horizon history draws

/-- The private offer game's value is the expectation of its path payoff. The draw law
has the uniform recognition and conditional private components established in `PaperGame`. -/
theorem PrivateOfferProfile.value_eq_integral_pathPayoff {game : Game}
    (profile : PrivateOfferProfile game) (player : game.Player) (history : PublicHistory game) :
    profile.value player history =
      ∫ draws, profile.pathPayoff player history draws ∂game.pathLaw := by
  simpa only [profile.toFull_value, profile.pathPayoff_projection, PublicHistory.toPublic_toFull]
    using profile.toFull.value_eq_integral_pathPayoff player history.toFull

end

end Bargaining.BaronFerejohn
