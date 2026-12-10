import Bargaining.BaronFerejohn.PaperGame

/-! A pure public equilibrium also rules out a profitable lottery over public unilateral
deviation plans. The bounds apply at every legal subgame root. -/

namespace Bargaining.BaronFerejohn

open MeasureTheory

theorem PureProfile.IsSubgamePerfect.mixed_unilateral {game : Game} {profile : PureProfile game}
    (hspe : profile.IsSubgamePerfect) {Seed : Type*} [MeasurableSpace Seed]
    (law : Measure Seed) [IsProbabilityMeasure law] (player : game.Player)
    (deviation : Seed → PureProfile game)
    (hdev : ∀ seed, (deviation seed).DeviatesOnly profile player) :
    (∀ history, history.IsLive →
      Integrable (fun seed => (deviation seed).value player history) law →
      (∫ seed, (deviation seed).value player history ∂law) ≤ profile.value player history) ∧
    (∀ history, history.IsLive → ∀ proposer,
      Integrable (fun seed => (deviation seed).roundValue history
        ((deviation seed).playRound history proposer) player) law →
      (∫ seed, (deviation seed).roundValue history
        ((deviation seed).playRound history proposer) player ∂law) ≤
        profile.roundValue history (profile.playRound history proposer) player) ∧
    ∀ history, history.IsLive → ∀ proposer offer remaining ballot,
      game.IsVotingPrefix remaining ballot →
      Integrable (fun seed => (deviation seed).roundValue history
        ((deviation seed).votingRound history proposer offer remaining ballot) player) law →
      (∫ seed, (deviation seed).roundValue history
        ((deviation seed).votingRound history proposer offer remaining ballot) player ∂law) ≤
        profile.roundValue history
          (profile.votingRound history proposer offer remaining ballot) player := by
  refine ⟨?_, ?_, ?_⟩
  · intro history hlive hintegrable
    simpa using integral_mono hintegrable (integrable_const (profile.value player history))
      (fun seed => hspe.beforeRecognition player (deviation seed) (hdev seed) history hlive)
  · intro history hlive proposer hintegrable
    simpa using integral_mono hintegrable
      (integrable_const (profile.roundValue history (profile.playRound history proposer) player))
      (fun seed => hspe.afterRecognition player (deviation seed) (hdev seed) history hlive proposer)
  · intro history hlive proposer offer remaining ballot hprefix hintegrable
    simpa using integral_mono hintegrable
      (integrable_const (profile.roundValue history
        (profile.votingRound history proposer offer remaining ballot) player))
      (fun seed => hspe.duringVoting player (deviation seed) (hdev seed) history hlive
        proposer offer remaining ballot hprefix)

end Bargaining.BaronFerejohn
