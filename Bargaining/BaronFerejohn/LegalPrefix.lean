import Bargaining.BaronFerejohn.Refinement
import Bargaining.BaronFerejohn.PaperGame

/-!
# Legal prefixes of the public ballot

Either vote by the next scheduled member produces another legal prefix.
The cutoff tree from the beginning of the ballot therefore determines
voting at every legal prefix, including those off the path of play.
-/

namespace Bargaining.BaronFerejohn

/-- Recording the next scheduled member's vote advances the legal prefix by one. -/
theorem Game.IsVotingPrefix.advance {game : Game} {voter : game.Player}
    {remaining : List game.Player} {ballot : game.Ballot}
    (hprefix : game.IsVotingPrefix (voter :: remaining) ballot) (vote : Bool) :
    game.IsVotingPrefix remaining (Function.update ballot voter (some vote)) := by
  obtain ⟨⟨count, _, horder⟩, hrecord⟩ := hprefix
  have hindex : count < (List.finRange game.n).length := by
    by_contra! hout
    rw [List.drop_eq_nil_of_le hout] at horder
    contradiction
  have htail : remaining = (List.finRange game.n).drop (count + 1) :=
    (List.cons.inj (horder.trans (List.drop_eq_getElem_cons hindex))).2
  have hnodup : (voter :: remaining).Nodup := by
    rw [horder]
    exact (List.nodup_finRange _).sublist (List.drop_sublist _ _)
  refine ⟨⟨count + 1, by simpa using hindex, htail⟩, fun player => ?_⟩
  by_cases hplayer : player = voter
  · subst player
    simp [(List.nodup_cons.mp hnodup).1]
  · simpa [Function.update_of_ne hplayer, hplayer] using hrecord player

/-- The cutoff tree from the empty ballot contains the subtree of every legal prefix. -/
theorem Profile.cutoffVoteTree_of_isVotingPrefix {game : Game} {profile : Profile game}
    {values : game.Player → ℝ} {history : History game} {draw : game.Draw} {offer : game.Offer}
    {remaining : List game.Player} {ballot : game.Ballot}
    (hroot : profile.CutoffVoteTree values history draw offer
      (List.finRange game.n) (fun _ => none))
    (hprefix : game.IsVotingPrefix remaining ballot) :
    profile.CutoffVoteTree values history draw offer remaining ballot := by
  obtain ⟨⟨count, hcount, rfl⟩, hrecord⟩ := hprefix
  induction count generalizing ballot with
  | zero =>
    have hempty : ballot = fun _ => none := by
      funext player
      cases h : ballot player with
      | none => rfl
      | some vote =>
        have hsome : (ballot player).isSome := by simp [h]
        exact ((hrecord player).mp hsome (List.mem_finRange player)).elim
    simpa [hempty] using hroot
  | succ count ih =>
    have hindex : count < (List.finRange game.n).length := by simpa using hcount
    let voter := (List.finRange game.n)[count]
    have hprevious :
        (List.finRange game.n).drop count = voter :: (List.finRange game.n).drop (count + 1) :=
      List.drop_eq_getElem_cons hindex
    have hnodup : (voter :: (List.finRange game.n).drop (count + 1)).Nodup := by
      rw [← hprevious]
      exact (List.nodup_finRange _).sublist (List.drop_sublist _ _)
    obtain ⟨vote, hvote⟩ := Option.isSome_iff_exists.mp
      ((hrecord voter).mpr (List.nodup_cons.mp hnodup).1)
    let previous := Function.update ballot voter none
    have hrecordPrevious (player : game.Player) :
        (previous player).isSome ↔ player ∉ (List.finRange game.n).drop count := by
      rw [hprevious]
      by_cases hplayer : player = voter
      · subst player
        simp [previous]
      · simpa [previous, Function.update_of_ne hplayer, hplayer] using hrecord player
    have htree := ih (Nat.le_of_succ_le hcount) hrecordPrevious
    rw [hprevious] at htree
    have hrestore : Function.update previous voter (some vote) = ballot := by
      funext player
      by_cases hplayer : player = voter
      · subst player
        simp [hvote]
      · simp [previous, Function.update_of_ne hplayer]
    have hchild : profile.CutoffVoteTree values history draw offer
        ((List.finRange game.n).drop (count + 1)) (Function.update previous voter (some vote)) := by
      cases vote
      · exact htree.2.1
      · exact htree.2.2
    simpa only [hrestore] using hchild

/-- If two profiles agree on votes at all legal prefixes, completing the same legal
prefix yields the same ballot under either profile. -/
theorem Profile.collectVotes_eq_of_legalVotes {game : Game} {profile other : Profile game}
    {history : History game} {draw : game.Draw} {offer : game.Offer}
    (hvote : ∀ voter remaining ballot, game.IsVotingPrefix (voter :: remaining) ballot →
      profile.vote history draw offer ballot voter = other.vote history draw offer ballot voter)
    {remaining : List game.Player} {ballot : game.Ballot}
    (hprefix : game.IsVotingPrefix remaining ballot) :
    profile.collectVotes history draw offer remaining ballot =
      other.collectVotes history draw offer remaining ballot := by
  induction remaining generalizing ballot with
  | nil => rfl
  | cons voter remaining ih =>
    simp only [Profile.collectVotes, hvote voter remaining ballot hprefix]
    exact ih (hprefix.advance _)

/-- A completed vote from any legal prefix contains a ballot for every legislator. -/
theorem Profile.collectVotes_isSome_of_isVotingPrefix {game : Game} (profile : Profile game)
    {history : History game} {draw : game.Draw} {offer : game.Offer}
    {remaining : List game.Player} {ballot : game.Ballot}
    (hprefix : game.IsVotingPrefix remaining ballot) (player : game.Player) :
    (profile.collectVotes history draw offer remaining ballot player).isSome := by
  induction remaining generalizing ballot with
  | nil => exact (hprefix.2 player).mpr (by simp)
  | cons voter remaining ih =>
    rw [Profile.collectVotes]
    exact ih (hprefix.advance _)

end Bargaining.BaronFerejohn
