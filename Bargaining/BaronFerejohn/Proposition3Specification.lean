import Bargaining.BaronFerejohn.Refinement
import Bargaining.BaronFerejohn.PaperPath

/-!
# Independent statement of the Proposition 3 check

This file states the required assumptions and conclusions without importing the implementation.
-/

namespace Bargaining.BaronFerejohn.Proposition3Specification

open MeasureTheory

noncomputable section

def ConstantContinuationWithRefinement {game : Game} (profile : Profile game) : Prop :=
  ∃ values : game.Player → ℝ,
    (∀ player (history : History game), history.toPublic.IsLive →
      profile.value player history = values player) ∧
    ∀ (history : History game), history.toPublic.IsLive → ∀ draw offer,
      profile.RefinedVoteTree values history draw offer (List.finRange game.n) (fun _ => none)

def StationaryRefined {game : Game} (profile : Profile game) : Prop :=
  (∀ (history : History game), history.toPublic.IsLive → ∀ draw,
    profile.offer history draw = profile.offer [] draw) ∧
  ConstantContinuationWithRefinement profile

def ValueStationaryRefined {game : Game} (profile : Profile game) : Prop :=
  ConstantContinuationWithRefinement profile ∧
  (∀ player (history : History game), history.toPublic.IsLive → ∀ draw,
    profile.roundValue history (profile.playRound history draw) player =
      profile.roundValue [] (profile.playRound [] draw) player) ∧
  (∀ player (history : History game), history.toPublic.IsLive →
    ∀ draw offer remaining ballot, game.IsVotingPrefix remaining ballot →
      profile.roundValue history (profile.votingRound history draw offer remaining ballot) player =
        profile.roundValue [] (profile.votingRound [] draw offer remaining ballot) player)

def AllocationAndVote {game : Game} (profile : Profile game) : Prop :=
  (∀ (history : History game), history.toPublic.IsLive → ∀ draw,
    profile.offer history draw = profile.offer [] draw) ∧
  (∃ invited : game.Draw → Finset game.Player,
    (∀ draw, game.proposer draw ∉ invited draw ∧ (invited draw).card = game.n / 2 ∧
      ∀ player, (profile.offer [] draw).val player =
        if player = game.proposer draw then 1 - (game.n / 2 : ℕ) * (game.delta / game.n)
        else if player ∈ invited draw then game.delta / game.n else 0) ∧
    (0 < game.delta → ∀ player,
      game.average (fun draw => if player ∈ invited draw then 1 else 0) =
        ((game.n / 2 : ℕ) : ℝ) / (game.n : ℝ))) ∧
  ∀ (history : History game), history.toPublic.IsLive → ∀ draw offer,
    profile.CutoffVoteTree (fun _ => 1 / game.n) history draw offer
      (List.finRange game.n) (fun _ => none)

def Claim : Prop :=
  ∀ (game : Game), Odd game.n → 3 ≤ game.n →
    game.n / 2 = (game.n - 1) / 2 ∧
    (∀ profile : PureProfile game,
      (profile.IsSubgamePerfect ∧ StationaryRefined profile.toFull) ↔
        AllocationAndVote profile.toFull) ∧
    (∀ profile : PureProfile game,
      (profile.IsSubgamePerfect ∧ ValueStationaryRefined profile.toFull) ↔
        AllocationAndVote profile.toFull)

def ImmediateAgreementAndValues : Prop :=
  ∀ {game : Game} {profile : Profile game}, AllocationAndVote profile →
    (∀ (history : History game), history.toPublic.IsLive → ∀ draw,
      game.Passes (profile.playRound history draw).ballot) ∧
    (∀ player (history : History game), history.toPublic.IsLive →
      profile.value player history = 1 / game.n)

def VotingRefinement : Prop :=
  ∀ {game : Game} (profile : Profile game) (values : game.Player → ℝ)
    (history : History game) (draw : game.Draw) (offer : game.Offer)
    (remaining : List game.Player) (ballot : game.Ballot), remaining.Nodup →
      (profile.RefinedVoteTree values history draw offer remaining ballot ↔
        profile.CutoffVoteTree values history draw offer remaining ballot)

def VotingContinuation : Prop :=
  ∀ {game : Game} {profile : Profile game} {values : game.Player → ℝ},
    (∀ player (history : History game), history.toPublic.IsLive →
      profile.value player history = values player) →
    ∀ {history : History game}, history.toPublic.IsLive →
    ∀ (draw : game.Draw) (offer : game.Offer) {voter : game.Player} {remaining : List game.Player}
      {ballot : game.Ballot}, game.IsVotingPrefix (voter :: remaining) ballot → ∀ vote : Bool,
      profile.voteValue values history draw offer voter remaining ballot vote =
        profile.roundValue history
          (profile.votingRound history draw offer remaining
            (Function.update ballot voter (some vote))) voter

def PureEquilibriumBridge : Prop :=
  ∀ {game : Game} (profile : PureProfile game),
    profile.IsSubgamePerfect ↔ profile.toFull.IsPublicSubgamePerfect

def PublicMixedDeviations : Prop :=
  ∀ {game : Game} {profile : PureProfile game}, profile.IsSubgamePerfect →
  ∀ {Seed : Type*} [MeasurableSpace Seed] (law : Measure Seed) [IsProbabilityMeasure law]
    (player : game.Player) (deviation : Seed → PureProfile game),
    (∀ seed, (deviation seed).DeviatesOnly profile player) →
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
          (profile.votingRound history proposer offer remaining ballot) player

def RecognitionPathLaw : Prop :=
  ∀ game : Game,
    game.pathLaw.map (fun draws round => game.proposer (draws round)) = game.publicPathLaw

def PurePathProjection : Prop :=
  ∀ {game : Game} (profile : PureProfile game) (player : game.Player)
    (history : History game) (draws : ℕ → game.Draw),
    profile.toFull.pathPayoff player history draws =
      profile.pathPayoff player history.toPublic (fun round => game.proposer (draws round))

def PureExpectedPayoff : Prop :=
  ∀ {game : Game} (profile : PureProfile game) (player : game.Player)
    (history : PublicHistory game),
    profile.value player history =
      ∫ draws, profile.pathPayoff player history draws ∂game.publicPathLaw

def PrivateExpectedPayoff : Prop :=
  ∀ {game : Game} (profile : PrivateOfferProfile game) (player : game.Player)
    (history : PublicHistory game),
    profile.value player history =
      ∫ draws, profile.pathPayoff player history draws ∂game.pathLaw

def UniformInvitationLottery : Prop :=
  ∀ (game : Game) (proposer : game.Player) (invited : Finset game.Player),
    invited ∈ game.invitationChoices proposer →
    game.invitationProbability proposer invited = 1 / ((game.n - 1).choose (game.n / 2) : ℝ)

end

end Bargaining.BaronFerejohn.Proposition3Specification
