import Bargaining.BaronFerejohn.Necessity
import Bargaining.BaronFerejohn.Prop3Support
import Bargaining.BaronFerejohn.LegalProfile
import Bargaining.BaronFerejohn.PaperPath

/-!
# Proposition 3 of Baron and Ferejohn (1989)

The public pure game uses only the recognized member and the public votes. The
randomized implementation uses a fresh private offer draw. The equilibrium
characterization of Proposition 3 concerns odd legislatures with at least three members.
-/

namespace Bargaining.BaronFerejohn

noncomputable section

/-- The source states its result for odd legislatures. -/
theorem Game.paper_coalition_size (game : Game) (hodd : Odd game.n) :
    game.n / 2 = (game.n - 1) / 2 := by
  obtain ⟨k, hk⟩ := hodd
  omega

/-- The recognized member acts identically in structurally equivalent live sessions,
holding the current recognition and any private offer draw fixed. -/
def Profile.StationaryOffersOnLive {game : Game} (profile : Profile game) : Prop :=
  ∀ history : History game, history.toPublic.IsLive →
    ∀ draw, profile.offer history draw = profile.offer [] draw

/-- The value of a new session is constant over the legal continuation histories. -/
def Profile.StationaryValuesOnLive {game : Game} (profile : Profile game)
    (values : game.Player → ℝ) : Prop :=
  ∀ player (history : History game), history.toPublic.IsLive → profile.value player history =
    values player

/-- Backward voting refinement is required on every real voting subgame, including every
feasible offer and every possible public sequence of prior votes within that session. -/
def Profile.RefinedVotingOnLive {game : Game} (profile : Profile game)
    (values : game.Player → ℝ) : Prop :=
  ∀ (history : History game), history.toPublic.IsLive → ∀ draw offer,
    profile.RefinedVoteTree values history draw offer (List.finRange game.n) (fun _ => none)

/-- Cutoff behavior at all the legal voting nodes. -/
def Profile.CutoffVotingOnLive {game : Game} (profile : Profile game)
    (values : game.Player → ℝ) : Prop :=
  ∀ (history : History game), history.toPublic.IsLive → ∀ draw offer,
    profile.CutoffVoteTree values history draw offer (List.finRange game.n) (fun _ => none)

theorem Profile.refinedVotingOnLive_iff_cutoffVotingOnLive {game : Game} (profile : Profile game)
    (values : game.Player → ℝ) :
    profile.RefinedVotingOnLive values ↔ profile.CutoffVotingOnLive values := by
  constructor <;> intro h history hlive draw offer
  · exact (profile.refinedVoteTree_iff_cutoffVoteTree _ _ _ _ _ _
      (List.nodup_finRange game.n)).mp (h history hlive draw offer)
  · exact (profile.refinedVoteTree_iff_cutoffVoteTree _ _ _ _ _ _
      (List.nodup_finRange game.n)).mpr (h history hlive draw offer)

/-- Stationary offers, stationary continuation values, and the paper's voting refinement. -/
def Profile.StationaryRefined {game : Game} (profile : Profile game) : Prop :=
  profile.StationaryOffersOnLive ∧
    ∃ values, profile.StationaryValuesOnLive values ∧ profile.RefinedVotingOnLive values

/-- The payoff vector after recognition is invariant across equivalent live histories. -/
def Profile.RecognizedValuesOnLive {game : Game} (profile : Profile game) : Prop :=
  ∀ player (history : History game), history.toPublic.IsLive → ∀ draw,
    profile.roundValue history (profile.playRound history draw) player =
      profile.roundValue [] (profile.playRound [] draw) player

/-- The payoff vector at a vote with the same current offer and public prefix is
invariant across the preceding live histories. -/
def Profile.VotingValuesOnLive {game : Game} (profile : Profile game) : Prop :=
  ∀ player (history : History game), history.toPublic.IsLive →
    ∀ draw offer remaining ballot, game.IsVotingPrefix remaining ballot →
      profile.roundValue history (profile.votingRound history draw offer remaining ballot) player =
        profile.roundValue [] (profile.votingRound [] draw offer remaining ballot) player

/-- The paper's value-based stationarity criterion at a fresh session, after
recognition, and during voting, together with its voting refinement. -/
def Profile.ValueStationaryRefined {game : Game} (profile : Profile game) : Prop :=
  (∃ values, profile.StationaryValuesOnLive values ∧ profile.RefinedVotingOnLive values) ∧
  profile.RecognizedValuesOnLive ∧ profile.VotingValuesOnLive

/-- Extend the actions at legal histories to the total functions of the auxiliary game.
The proof uses the extension only after establishing equality on the legal histories. -/
def Profile.stationaryExtension {game : Game} (profile : Profile game)
    (values : game.Player → ℝ) : Profile game where
  offer := fun _ => profile.offer []
  vote := fun _ _ offer _ voter => game.cutoff values offer voter

/-- For the paper's allocation formula, an invitation balance suffices. The full
conditional uniform lottery and the deterministic cycle are particular cases. -/
def Profile.PaperForm {game : Game} (profile : Profile game) : Prop :=
  profile.StationaryOffersOnLive ∧
    profile.BalancedOffersAt [] ∧
    profile.CutoffVotingOnLive (fun _ => game.fairValue)

private theorem empty_history_live (game : Game) :
    (History.toPublic ([] : History game)).IsLive := by
  simp [History.toPublic, PublicHistory.IsLive]

theorem Profile.RefinedVotingOnLive.cutoffAt {game : Game} {profile : Profile game}
    {values : game.Player → ℝ} (hrefined : profile.RefinedVotingOnLive values)
    (history : History game) (hlive : history.toPublic.IsLive)
    (draw : game.Draw) (offer : game.Offer) (voter : game.Player) :
    (profile.votingRound history draw offer (List.finRange game.n) (fun _ => none)).ballot voter =
      some (decide (game.delta * values voter ≤ offer.val voter)) := by
  have htree := (profile.refinedVotingOnLive_iff_cutoffVotingOnLive values).mp hrefined
    history hlive draw offer
  simpa only [Profile.votingRound, List.mem_finRange, if_true, Game.cutoff] using
    Profile.collectVotes_of_cutoffVoteTree htree voter

private theorem Profile.votingRoundValue_of_stationary {game : Game} {profile : Profile game}
    {values : game.Player → ℝ} (hstationary : profile.StationaryValuesOnLive values)
    {history : History game} (hlive : history.toPublic.IsLive)
    (draw : game.Draw) (offer : game.Offer) {remaining : List game.Player}
    {ballot : game.Ballot} (hprefix : game.IsVotingPrefix remaining ballot)
    (player : game.Player) :
    profile.roundValue history (profile.votingRound history draw offer remaining ballot) player =
      (profile.votingRound history draw offer remaining ballot).payoff player (values player) := by
  let round := profile.votingRound history draw offer remaining ballot
  change round.payoff player (profile.value player (round :: history)) =
    round.payoff player (values player)
  by_cases hpass : game.Passes round.ballot
  · simp only [Round.payoff, if_pos hpass]
  · have hnext : (History.toPublic (round :: history)).IsLive :=
      profile.votingRound_cons_isLive hlive draw offer hprefix hpass
    exact congrArg (round.payoff player) (hstationary player _ hnext)

/-- Stationary continuation and the source cutoff give the same voting-subgame payoff
at the same offer and ballot prefix in any two sessions. -/
theorem Profile.votingValuesOnLive_of_stationary {game : Game} {profile : Profile game}
    {values : game.Player → ℝ} (hvalues : profile.StationaryValuesOnLive values)
    (hcutoff : profile.CutoffVotingOnLive values) : profile.VotingValuesOnLive := by
  intro player history hlive draw offer remaining ballot hprefix
  have htree := Profile.cutoffVoteTree_of_isVotingPrefix
    (hcutoff history hlive draw offer) hprefix
  have htree_zero := Profile.cutoffVoteTree_of_isVotingPrefix
    (hcutoff [] (empty_history_live game) draw offer) hprefix
  have hballots : profile.collectVotes history draw offer remaining ballot =
      profile.collectVotes [] draw offer remaining ballot := by
    funext voter
    exact (Profile.collectVotes_of_cutoffVoteTree htree voter).trans
      (Profile.collectVotes_of_cutoffVoteTree htree_zero voter).symm
  have hround : profile.votingRound history draw offer remaining ballot =
      profile.votingRound [] draw offer remaining ballot := by
    rw [Profile.votingRound, Profile.votingRound, hballots]
  rw [Profile.votingRoundValue_of_stationary hvalues hlive draw offer hprefix player,
    Profile.votingRoundValue_of_stationary hvalues (empty_history_live game) draw offer hprefix
      player, hround]

private theorem Profile.sameLegalActions_stationaryExtension {game : Game}
    {profile : Profile game} {values : game.Player → ℝ}
    (hstat : profile.StationaryOffersOnLive) (hcut : profile.CutoffVotingOnLive values) :
    profile.SameLegalActions (profile.stationaryExtension values) := by
  constructor
  · exact hstat
  · intro history hlive draw offer voter remaining ballot hprefix
    exact (Profile.cutoffVoteTree_of_isVotingPrefix (hcut history hlive draw offer) hprefix).1

private theorem Profile.stationaryExtension_votesAtFairPrice {game : Game}
    (profile : Profile game) :
    (profile.stationaryExtension (fun _ => game.fairValue)).VotesAtFairPrice := by
  intro history draw offer ballot voter
  simp only [Profile.stationaryExtension, Game.cutoff, Game.thresholdVote,
    game.discounted_fairValue]

private theorem Profile.live_refined_outcome {game : Game} {profile : Profile game}
    {values : game.Player → ℝ} (hsize : 3 ≤ game.n)
    (hvalues : profile.StationaryValuesOnLive values)
    (hrefined : profile.RefinedVotingOnLive values)
    (hoptimal : ∀ (history : History game), history.toPublic.IsLive → ∀ draw offer,
      game.quota ≤ (game.supporters values offer).card →
        offer.val (game.proposer draw) ≤
          profile.roundValue history (profile.playRound history draw) (game.proposer draw)) :
    LiveRefinedOutcome profile values (fun history => history.toPublic.IsLive) := by
  let live (history : History game) := history.toPublic.IsLive
  have hnext (history : History game) (hlive : live history) (draw : game.Draw)
      (hreject : ¬ game.Passes (profile.playRound history draw).ballot) :
      live (profile.playRound history draw :: history) :=
    profile.votingRound_cons_isLive hlive draw _ (game.empty_isVotingPrefix) hreject
  have hcutoff (history : History game) (hlive : live history) :=
    hrefined.cutoffAt history hlive
  exact stationary_necessity_on_live profile values hsize live (empty_history_live game)
    hnext hvalues hcutoff hoptimal

private theorem Profile.paperForm_of_live_outcome {game : Game} {profile : Profile game}
    {values : game.Player → ℝ}
    (hresult : LiveRefinedOutcome profile values (fun history => history.toPublic.IsLive))
    (hstat : profile.StationaryOffersOnLive) (hrefined : profile.RefinedVotingOnLive values) :
    profile.PaperForm := by
  have hcutoff := (profile.refinedVotingOnLive_iff_cutoffVotingOnLive values).mp hrefined
  have hfair : values = fun _ => game.fairValue := funext hresult.values_eq_fair
  refine ⟨hstat, ?_, hfair ▸ hcutoff⟩
  simpa only [Profile.BalancedOffersAt, Game.invitationShare] using
    hresult.allocation [] (empty_history_live game)

/-- The prescribed offers and votes yield a stationary refined equilibrium at every
legal history, even for deviations with access to the auxiliary full draw. -/
theorem Profile.PaperForm.suffices {game : Game} {profile : Profile game}
    (hform : profile.PaperForm) :
    profile.IsLegalSubgamePerfect ∧ profile.StationaryRefined := by
  obtain ⟨hstat, hinitial, hcut⟩ := hform
  have hbalanced : (profile.stationaryExtension (fun _ => game.fairValue)).BalancedOffers :=
    fun _ => hinitial
  have hsame := Profile.sameLegalActions_stationaryExtension hstat hcut
  obtain ⟨hspe, hvalues, _⟩ := hbalanced.suffices profile.stationaryExtension_votesAtFairPrice
  refine ⟨hsame.isLegalSubgamePerfect hspe, hstat, fun _ => game.fairValue, ?_, ?_⟩
  · intro player history hlive
    exact (hsame.value player history hlive).trans (hvalues player history)
  · exact (profile.refinedVotingOnLive_iff_cutoffVotingOnLive _).mpr hcut

/-- All first offers are adopted and the ex ante value is 1/n in every legal continuation. -/
theorem Profile.PaperForm.immediate_agreement_and_values {game : Game} {profile : Profile game}
    (hform : profile.PaperForm) :
    (∀ (history : History game), history.toPublic.IsLive → ∀ draw,
      game.Passes (profile.playRound history draw).ballot) ∧
    profile.StationaryValuesOnLive (fun _ => game.fairValue) := by
  obtain ⟨hstat, hinitial, hcut⟩ := hform
  have hbalanced : (profile.stationaryExtension (fun _ => game.fairValue)).BalancedOffers :=
    fun _ => hinitial
  have hsame := Profile.sameLegalActions_stationaryExtension hstat hcut
  have hvote := profile.stationaryExtension_votesAtFairPrice
  have hpasses := hbalanced.passes hvote.refinedVoting.cutoffVoting
  have hvalues := (hbalanced.suffices hvote).2.1
  constructor
  · intro history hlive draw
    rw [hsame.playRound history hlive draw]
    exact hpasses history draw
  · intro player history hlive
    exact (hsame.value player history hlive).trans (hvalues player history)

/-- In the proposed form, all structurally equivalent public subgames have the same
values, including the subgames after recognition and during voting. -/
theorem Profile.PaperForm.valueStationaryRefined {game : Game} {profile : Profile game}
    (hform : profile.PaperForm) : profile.ValueStationaryRefined := by
  obtain ⟨hpass, hvalues⟩ := hform.immediate_agreement_and_values
  obtain ⟨hstat, _, hcutoff⟩ := hform
  refine ⟨⟨fun _ => game.fairValue, hvalues,
    (profile.refinedVotingOnLive_iff_cutoffVotingOnLive _).mpr hcutoff⟩, ?_,
    Profile.votingValuesOnLive_of_stationary hvalues hcutoff⟩
  intro player history hlive draw
  simp only [Profile.roundValue, Round.payoff, if_pos (hpass history hlive draw),
    if_pos (hpass [] (empty_history_live game) draw)]
  exact congrArg (fun offer : game.Offer => offer.val player) (hstat history hlive draw)

/-- Both directions with stationary offers in the public pure strategy game. -/
theorem PureProfile.paper_proposition3 {game : Game} (profile : PureProfile game)
    (hsize : 3 ≤ game.n) :
    (profile.IsSubgamePerfect ∧ profile.toFull.StationaryRefined) ↔ profile.toFull.PaperForm := by
  constructor
  · rintro ⟨hspe, hstat, values, hvalues, hrefined⟩
    have hresult := Profile.live_refined_outcome hsize hvalues hrefined
      (fun history hlive draw offer => profile.optimalProposalsAt hspe history hlive draw offer
        (hrefined.cutoffAt history hlive draw offer))
    exact Profile.paperForm_of_live_outcome hresult hstat hrefined
  · intro hform
    exact ⟨PureProfile.isSubgamePerfect_of_legal hform.suffices.1, hform.suffices.2⟩

/-- Characterization of the finite-seed implementation of the uniform lottery,
with stationarity holding at a fixed seed and voting using the public history. -/
theorem PrivateOfferProfile.finite_lottery_characterization {game : Game}
    (profile : PrivateOfferProfile game)
    (hsize : 3 ≤ game.n) :
    (profile.IsSubgamePerfect ∧ profile.toFull.StationaryRefined) ↔ profile.toFull.PaperForm := by
  constructor
  · rintro ⟨hspe, hstat, values, hvalues, hrefined⟩
    have hresult := Profile.live_refined_outcome hsize hvalues hrefined
      (fun history hlive draw offer => profile.optimalProposalsAt hspe history hlive draw offer
        (hrefined.cutoffAt history hlive draw offer))
    exact Profile.paperForm_of_live_outcome hresult hstat hrefined
  · intro hform
    exact ⟨PrivateOfferProfile.isSubgamePerfect_of_legal hform.suffices.1, hform.suffices.2⟩

/-- With at least three members, value stationarity implies stationary offers in a
public pure subgame-perfect equilibrium with refined voting. -/
theorem PureProfile.paper_proposition3_of_valueStationarity {game : Game}
    (profile : PureProfile game) (hsize : 3 ≤ game.n) :
    (profile.IsSubgamePerfect ∧ profile.toFull.ValueStationaryRefined) ↔
      profile.toFull.PaperForm := by
  constructor
  · rintro ⟨hspe, ⟨values, hvalues, hrefined⟩, hrecognized, _⟩
    have hresult := Profile.live_refined_outcome hsize hvalues hrefined
      (fun history hlive draw offer => profile.optimalProposalsAt hspe history hlive draw offer
        (hrefined.cutoffAt history hlive draw offer))
    apply Profile.paperForm_of_live_outcome hresult _ hrefined
    intro history hlive draw
    apply Subtype.ext
    funext player
    have h := hrecognized player history hlive draw
    simp only [Profile.roundValue, Round.payoff, if_pos (hresult.passes history hlive draw),
      if_pos (hresult.passes [] (empty_history_live game) draw)] at h
    exact h
  · intro hform
    exact ⟨PureProfile.isSubgamePerfect_of_legal hform.suffices.1,
      hform.valueStationaryRefined⟩

/-- Proposition 3 for pure public profiles in an odd legislature with at least three
members. Both formulations use the voting refinement. -/
theorem paper_proposition3 (game : Game) (hodd : Odd game.n) (hsize : 3 ≤ game.n) :
    game.n / 2 = (game.n - 1) / 2 ∧
    (∀ profile : PureProfile game,
      (profile.IsSubgamePerfect ∧ profile.toFull.StationaryRefined) ↔ profile.toFull.PaperForm) ∧
    (∀ profile : PureProfile game,
      (profile.IsSubgamePerfect ∧ profile.toFull.ValueStationaryRefined) ↔
        profile.toFull.PaperForm) :=
  ⟨game.paper_coalition_size hodd, fun profile => profile.paper_proposition3 hsize,
    fun profile => profile.paper_proposition3_of_valueStationarity hsize⟩

/-- At a legal voting node the backward comparison uses the actual payoff following
either possible vote, with the actual continuation if the proposal is rejected. -/
theorem Profile.voteValue_eq_legal_roundValue {game : Game} {profile : Profile game}
    {values : game.Player → ℝ} (hstationary : profile.StationaryValuesOnLive values)
    {history : History game} (hlive : history.toPublic.IsLive)
    (draw : game.Draw) (offer : game.Offer) {voter : game.Player} {remaining : List game.Player}
    {ballot : game.Ballot} (hprefix : game.IsVotingPrefix (voter :: remaining) ballot)
    (vote : Bool) :
    profile.voteValue values history draw offer voter remaining ballot vote =
      profile.roundValue history
        (profile.votingRound history draw offer remaining
          (Function.update ballot voter (some vote))) voter := by
  exact (Profile.votingRoundValue_of_stationary hstationary hlive draw offer
    (hprefix.advance vote) voter).symm

private theorem Game.balancedInvitations_eligible (game : Game) (proposer : game.Player) :
    proposer ∉ game.balancedInvitations proposer ∧
      (game.balancedInvitations proposer).card = game.n / 2 := by
  obtain ⟨hothers, hcard⟩ := Finset.mem_powersetCard.mp
    (game.balancedInvitations_mem_choices proposer)
  exact ⟨fun hin => (Finset.mem_erase.mp (hothers hin)).1 rfl, hcard⟩

/-- The deterministic invitation rule of note 16, using the next members in cyclic order. -/
def Game.deterministicStationary (game : Game) : PureProfile game where
  offer := fun _ proposer => game.invitationOffer proposer (game.balancedInvitations proposer)
    (game.balancedInvitations_eligible proposer).1 (game.balancedInvitations_eligible proposer).2
  vote := fun _ _ offer _ voter => game.thresholdVote offer voter

/-- The cyclic profile is a pure stationary refined perfect equilibrium. -/
theorem Game.deterministicStationary_isStationaryRefined (game : Game) :
    game.deterministicStationary.IsSubgamePerfect ∧
      game.deterministicStationary.toFull.StationaryRefined := by
  apply (fun hform => (Profile.PaperForm.suffices hform).imp
    PureProfile.isSubgamePerfect_of_legal id)
  refine ⟨fun _ _ _ => rfl, ?_, ?_⟩
  · refine ⟨fun draw => game.balancedInvitations (game.proposer draw), ?_, ?_⟩
    · intro draw
      exact ⟨(game.balancedInvitations_eligible _).1,
        (game.balancedInvitations_eligible _).2, fun _ => rfl⟩
    · intro _ player
      rw [game.average_proposer (fun proposer =>
        if player ∈ game.balancedInvitations proposer then (1 : ℝ) else 0)]
      unfold Game.recognitionAverage
      rw [← Finset.sum_filter]
      simp [game.balancedInvitations_incoming]
  · intro history _ draw offer
    apply Profile.cutoffVoteTree_of_votes_at_cutoff
    intro ballot voter
    change game.thresholdVote offer voter = game.cutoff (fun _ => game.fairValue) offer voter
    simp only [Game.thresholdVote, Game.cutoff, game.discounted_fairValue]

/-- The symmetric randomized equilibrium and its refinement give the same characterization. -/
theorem Game.privateStationary_paperForm (game : Game) (hsize : 3 ≤ game.n) :
    game.privateStationary.toFull.PaperForm := by
  apply (PrivateOfferProfile.finite_lottery_characterization game.privateStationary hsize).mp
  refine ⟨game.privateStationary_isSubgamePerfect, ?_⟩
  rw [game.privateStationary_toFull]
  refine ⟨fun _ _ _ => rfl, fun _ => game.fairValue, ?_, ?_⟩
  · exact fun player history _ => game.stationary_value player history
  · have hvote : game.stationary.VotesAtFairPrice := fun _ _ _ _ _ => rfl
    exact fun history _ => hvote.refinedVoting history

end

end Bargaining.BaronFerejohn
