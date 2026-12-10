import Bargaining.BaronFerejohn.Proposition3Specification
import Bargaining.BaronFerejohn.Proposition3
import Bargaining.BaronFerejohn.PublicMixtures

/-! Check the types of the characterization and its outcome against the source specification. -/

namespace Bargaining.BaronFerejohn

example : True := by
  have characterization := @paper_proposition3
  guard_hyp characterization :~ Proposition3Specification.Claim
  have outcome := @Profile.PaperForm.immediate_agreement_and_values
  guard_hyp outcome :~ Proposition3Specification.ImmediateAgreementAndValues
  exact True.intro

example : True := by
  have voting := @Profile.refinedVoteTree_iff_cutoffVoteTree
  guard_hyp voting :~ Proposition3Specification.VotingRefinement
  have continuation := @Profile.voteValue_eq_legal_roundValue
  guard_hyp continuation :~ Proposition3Specification.VotingContinuation
  have publicEquilibrium := @PureProfile.isSubgamePerfect_iff
  guard_hyp publicEquilibrium :~ Proposition3Specification.PureEquilibriumBridge
  have recognition := @Game.pathLaw_map_public
  guard_hyp recognition :~ Proposition3Specification.RecognitionPathLaw
  have realization := @PureProfile.pathPayoff_projection
  guard_hyp realization :~ Proposition3Specification.PurePathProjection
  have publicPayoff := @PureProfile.value_eq_integral_publicPayoff
  guard_hyp publicPayoff :~ Proposition3Specification.PureExpectedPayoff
  have privatePayoff := @PrivateOfferProfile.value_eq_integral_pathPayoff
  guard_hyp privatePayoff :~ Proposition3Specification.PrivateExpectedPayoff
  have lottery := @Game.invitationProbability_uniform
  guard_hyp lottery :~ Proposition3Specification.UniformInvitationLottery
  have publicMixtures := @PureProfile.IsSubgamePerfect.mixed_unilateral.{0}
  guard_hyp publicMixtures :~ Proposition3Specification.PublicMixedDeviations.{0}
  exact True.intro

end Bargaining.BaronFerejohn
