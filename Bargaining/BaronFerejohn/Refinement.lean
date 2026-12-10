import Bargaining.BaronFerejohn.ConverseBase

/-!
# Backward refinement of the public vote

Once the later votes are fixed, compare casting yes and no. If the payoffs are tied,
use the article's convention: vote as if decisive, in favor at equality with the
discounted value of another round. The tree examines each public prefix reachable
by *either* ballot at every preceding node.
-/

namespace Bargaining.BaronFerejohn

noncomputable section

/-- A legislator votes for a share at least as large as the rejected proposal's value. -/
def Game.cutoff (game : Game) (values : game.Player → ℝ)
    (offer : game.Offer) (voter : game.Player) : Bool :=
  decide (game.delta * values voter ≤ offer.val voter)

/-- The payoff from one vote and the remaining voting subgame. -/
def Profile.voteValue {game : Game} (profile : Profile game) (values : game.Player → ℝ)
    (history : History game) (draw : game.Draw) (offer : game.Offer)
    (voter : game.Player) (remaining : List game.Player) (ballot : game.Ballot)
    (vote : Bool) : ℝ :=
  (profile.votingRound history draw offer remaining
    (Function.update ballot voter (some vote))).payoff voter (values voter)

/-- The backward choice once later votes have been specified. -/
def Profile.refinedVote {game : Game} (profile : Profile game) (values : game.Player → ℝ)
    (history : History game) (draw : game.Draw) (offer : game.Offer)
    (voter : game.Player) (remaining : List game.Player) (ballot : game.Ballot) : Bool :=
  let yes := profile.voteValue values history draw offer voter remaining ballot true
  let no := profile.voteValue values history draw offer voter remaining ballot false
  if yes = no then game.cutoff values offer voter else decide (no < yes)

/-- Backward refinement of a finite vote at each public prefix. -/
def Profile.RefinedVoteTree {game : Game} (profile : Profile game)
    (values : game.Player → ℝ) (history : History game) (draw : game.Draw) (offer : game.Offer) :
    List game.Player → game.Ballot → Prop
  | [], _ => True
  | voter :: remaining, ballot =>
    profile.vote history draw offer ballot voter =
        profile.refinedVote values history draw offer voter remaining ballot ∧
      RefinedVoteTree profile values history draw offer remaining
        (Function.update ballot voter (some false)) ∧
      RefinedVoteTree profile values history draw offer remaining
        (Function.update ballot voter (some true))

/-- The local refinement holds for any offer, including offers off the equilibrium path. -/
def Profile.RefinedVoting {game : Game} (profile : Profile game)
    (values : game.Player → ℝ) : Prop :=
  ∀ history draw offer,
    profile.RefinedVoteTree values history draw offer (List.finRange game.n) (fun _ => none)

/-- Every ballot at a legal node in this vote tree is the continuation cutoff ballot. -/
def Profile.CutoffVoteTree {game : Game} (profile : Profile game)
    (values : game.Player → ℝ) (history : History game) (draw : game.Draw) (offer : game.Offer) :
    List game.Player → game.Ballot → Prop
  | [], _ => True
  | voter :: remaining, ballot =>
    profile.vote history draw offer ballot voter = game.cutoff values offer voter ∧
      CutoffVoteTree profile values history draw offer remaining
        (Function.update ballot voter (some false)) ∧
      CutoffVoteTree profile values history draw offer remaining
        (Function.update ballot voter (some true))

/-- Completing a sincere vote records the cutoff for the remaining voters and preserves
all the votes already recorded. -/
theorem Profile.collectVotes_of_cutoffVoteTree {game : Game} {profile : Profile game}
    {values : game.Player → ℝ} {history : History game} {draw : game.Draw} {offer : game.Offer}
    {remaining : List game.Player} {ballot : game.Ballot}
    (hsincere : profile.CutoffVoteTree values history draw offer remaining ballot)
    (player : game.Player) :
    profile.collectVotes history draw offer remaining ballot player =
      if player ∈ remaining then some (game.cutoff values offer player) else ballot player := by
  induction remaining generalizing ballot with
  | nil => simp [Profile.collectVotes]
  | cons voter remaining ih =>
    have hrest : profile.CutoffVoteTree values history draw offer remaining
        (Function.update ballot voter (some (profile.vote history draw offer ballot voter))) := by
      cases hvote : profile.vote history draw offer ballot voter
      · simpa only [hvote] using hsincere.2.1
      · simpa only [hvote] using hsincere.2.2
    rw [Profile.collectVotes, ih hrest]
    by_cases hmem : player ∈ remaining
    · simp [hmem]
    · by_cases hvoter : player = voter
      · subst voter
        simp [hmem, hsincere.1]
      · simp [hmem, hvoter, Function.update_of_ne]

private theorem Profile.refinedVote_eq_cutoff {game : Game} {profile : Profile game}
    {values : game.Player → ℝ} {history : History game} {draw : game.Draw} {offer : game.Offer}
    {voter : game.Player} {remaining : List game.Player} {ballot : game.Ballot}
    (hmem : voter ∉ remaining)
    (hno : profile.CutoffVoteTree values history draw offer remaining
      (Function.update ballot voter (some false)))
    (hyes : profile.CutoffVoteTree values history draw offer remaining
      (Function.update ballot voter (some true))) :
    profile.refinedVote values history draw offer voter remaining ballot =
      game.cutoff values offer voter := by
  let noBallot := profile.collectVotes history draw offer remaining
    (Function.update ballot voter (some false))
  let yesBallot := profile.collectVotes history draw offer remaining
    (Function.update ballot voter (some true))
  have hpass (hn : game.Passes noBallot) : game.Passes yesBallot := by
    apply game.passes_of_yes_subset _ hn
    intro player
    change profile.collectVotes history draw offer remaining
      (Function.update ballot voter (some false)) player = some true →
      profile.collectVotes history draw offer remaining
        (Function.update ballot voter (some true)) player = some true
    rw [Profile.collectVotes_of_cutoffVoteTree hno, Profile.collectVotes_of_cutoffVoteTree hyes]
    by_cases hp : player = voter
    · subst player
      simp [hmem]
    · simp [Function.update_of_ne hp]
  unfold Profile.refinedVote Profile.voteValue Profile.votingRound Round.payoff
  change (if (if game.Passes yesBallot then offer.val voter else game.delta * values voter) =
      (if game.Passes noBallot then offer.val voter else game.delta * values voter) then
      game.cutoff values offer voter
    else decide ((if game.Passes noBallot then offer.val voter else game.delta * values voter) <
      (if game.Passes yesBallot then offer.val voter else game.delta * values voter))) =
      game.cutoff values offer voter
  by_cases hn : game.Passes noBallot
  · simp [hn, hpass hn]
  · by_cases hy : game.Passes yesBallot
    · simp only [if_neg hn, if_pos hy]
      by_cases heq : offer.val voter = game.delta * values voter
      · simp [heq]
      · have hiff : game.delta * values voter < offer.val voter ↔
            game.delta * values voter ≤ offer.val voter :=
          ⟨le_of_lt, fun h => lt_of_le_of_ne h (Ne.symm heq)⟩
        rw [if_neg heq, Game.cutoff]
        by_cases habove : game.delta * values voter ≤ offer.val voter
        · simp only [decide_eq_true habove, decide_eq_true (hiff.mpr habove)]
        · simp only [decide_eq_false habove, decide_eq_false (habove ∘ hiff.mp)]
    · simp [hy, hn]

/-- Backward voting refinement with the paper's indifference convention is equivalent to
the cutoff at every node of the finite, ordered ballot tree. -/
theorem Profile.refinedVoteTree_iff_cutoffVoteTree {game : Game} (profile : Profile game)
    (values : game.Player → ℝ) (history : History game) (draw : game.Draw) (offer : game.Offer)
    (remaining : List game.Player) (ballot : game.Ballot) (hnodup : remaining.Nodup) :
    profile.RefinedVoteTree values history draw offer remaining ballot ↔
      profile.CutoffVoteTree values history draw offer remaining ballot := by
  induction remaining generalizing ballot with
  | nil => simp [Profile.RefinedVoteTree, Profile.CutoffVoteTree]
  | cons voter remaining ih =>
    obtain ⟨hnotmem, hrest⟩ := List.nodup_cons.mp hnodup
    simp only [Profile.RefinedVoteTree, Profile.CutoffVoteTree, ih _ hrest]
    constructor
    · rintro ⟨hvote, hno, hyes⟩
      exact ⟨hvote.trans (Profile.refinedVote_eq_cutoff hnotmem hno hyes), hno, hyes⟩
    · rintro ⟨hvote, hno, hyes⟩
      exact ⟨hvote.trans (Profile.refinedVote_eq_cutoff hnotmem hno hyes).symm, hno, hyes⟩

/-- The vote cutoff throughout the ballot tree follows from the sequential refinement. -/
theorem Profile.refinedVoting_cutoffTree {game : Game} (profile : Profile game)
    {values : game.Player → ℝ} (hrefined : profile.RefinedVoting values)
    (history : History game) (draw : game.Draw) (offer : game.Offer) :
    profile.CutoffVoteTree values history draw offer (List.finRange game.n) (fun _ => none) :=
  (profile.refinedVoteTree_iff_cutoffVoteTree values history draw offer _ _
    (List.nodup_finRange game.n)).mp (hrefined history draw offer)

/-- Start-of-vote behavior used by the proposal comparison theorem. -/
theorem Profile.RefinedVoting.cutoffVoting {game : Game} {profile : Profile game}
    {values : game.Player → ℝ} (hrefined : profile.RefinedVoting values) :
    profile.CutoffVoting values := by
  intro history draw offer voter
  have htree := profile.refinedVoting_cutoffTree hrefined history draw offer
  simpa only [Profile.votingRound, List.mem_finRange, if_true, Game.cutoff] using
    Profile.collectVotes_of_cutoffVoteTree htree voter

end

end Bargaining.BaronFerejohn
