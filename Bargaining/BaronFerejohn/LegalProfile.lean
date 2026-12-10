import Bargaining.BaronFerejohn.LegalPrefix

/-!
# Equivalence on the legal game tree

Two profiles may differ on completed histories after adoption or on malformed
ballots. Payoffs and the unilateral-deviation inequalities on the actual
closed-rule game tree only depend on their actions at legal nodes.
-/

namespace Bargaining.BaronFerejohn

noncomputable section

/-- Two profiles agree on all proposals and votes in the legal game tree. -/
def Profile.SameLegalActions {game : Game} (profile other : Profile game) : Prop :=
  (∀ history : History game, history.toPublic.IsLive → ∀ draw,
    profile.offer history draw = other.offer history draw) ∧
  ∀ (history : History game), history.toPublic.IsLive → ∀ draw offer voter remaining ballot,
    game.IsVotingPrefix (voter :: remaining) ballot →
    profile.vote history draw offer ballot voter = other.vote history draw offer ballot voter

private theorem completed_rejection_isLive {game : Game} {history : History game}
    (hlive : history.toPublic.IsLive) (round : Round game)
    (hcomplete : ∀ voter, (round.ballot voter).isSome)
    (hreject : ¬ game.Passes round.ballot) :
    (History.toPublic (round :: history)).IsLive := by
  intro past hpast
  change past ∈ round.toPublic :: history.toPublic at hpast
  rcases List.mem_cons.mp hpast with rfl | hpast
  · exact ⟨hcomplete, hreject⟩
  · exact hlive past hpast

/-- Rejection after a legal vote produces another live history. -/
theorem Profile.votingRound_cons_isLive {game : Game} (profile : Profile game)
    {history : History game} (hlive : history.toPublic.IsLive)
    (draw : game.Draw) (offer : game.Offer)
    {remaining : List game.Player} {ballot : game.Ballot}
    (hprefix : game.IsVotingPrefix remaining ballot)
    (hreject : ¬ game.Passes (profile.votingRound history draw offer remaining ballot).ballot) :
    (History.toPublic
      (profile.votingRound history draw offer remaining ballot :: history)).IsLive :=
  completed_rejection_isLive hlive _
    (profile.collectVotes_isSome_of_isVotingPrefix hprefix) hreject

/-- A legal round is identical under profiles that agree on legal actions. -/
theorem Profile.SameLegalActions.votingRound {game : Game} {profile other : Profile game}
    (hsame : profile.SameLegalActions other)
    {history : History game} (hlive : history.toPublic.IsLive)
    (draw : game.Draw) (offer : game.Offer)
    {remaining : List game.Player} {ballot : game.Ballot}
    (hprefix : game.IsVotingPrefix remaining ballot) :
    profile.votingRound history draw offer remaining ballot =
      other.votingRound history draw offer remaining ballot := by
  unfold Profile.votingRound
  rw [Profile.collectVotes_eq_of_legalVotes (hsame.2 history hlive draw offer) hprefix]

/-- The full round starting at a live recognition node is identical. -/
theorem Profile.SameLegalActions.playRound {game : Game} {profile other : Profile game}
    (hsame : profile.SameLegalActions other)
    (history : History game) (hlive : history.toPublic.IsLive) (draw : game.Draw) :
    profile.playRound history draw = other.playRound history draw := by
  unfold Profile.playRound
  rw [hsame.1 history hlive draw]
  exact hsame.votingRound hlive draw _ (game.empty_isVotingPrefix)

/-- From any live history, finite-horizon payoffs depend only on legal actions. -/
theorem Profile.SameLegalActions.truncatedPayoff {game : Game} {profile other : Profile game}
    (hsame : profile.SameLegalActions other) (player : game.Player) (horizon : ℕ)
    {history : History game} (hlive : history.toPublic.IsLive) :
    profile.truncatedPayoff player horizon history =
      other.truncatedPayoff player horizon history := by
  induction horizon generalizing history with
  | zero => rfl
  | succ horizon ih =>
    simp only [Profile.truncatedPayoff]
    congr 1
    funext draw
    dsimp only
    rw [← hsame.playRound history hlive draw]
    by_cases hpass : game.Passes (profile.playRound history draw).ballot
    · simp only [Round.payoff, if_pos hpass]
    · have hnext : (History.toPublic (profile.playRound history draw :: history)).IsLive :=
        profile.votingRound_cons_isLive hlive draw _ (game.empty_isVotingPrefix) hpass
      simp only [Round.payoff, if_neg hpass, ih hnext]

/-- Taking the supremum of finite-horizon payoffs preserves equality. -/
theorem Profile.SameLegalActions.value {game : Game} {profile other : Profile game}
    (hsame : profile.SameLegalActions other) (player : game.Player)
    (history : History game) (hlive : history.toPublic.IsLive) :
    profile.value player history = other.value player history := by
  simp only [Profile.value, hsame.truncatedPayoff player _ hlive]

/-- A completed vote fixes the current outcome and only rejected offers have a continuation. -/
theorem Profile.SameLegalActions.roundValue {game : Game} {profile other : Profile game}
    (hsame : profile.SameLegalActions other)
    {history : History game} (hlive : history.toPublic.IsLive) (round : Round game)
    (hcomplete : ∀ voter, (round.ballot voter).isSome) (player : game.Player) :
    profile.roundValue history round player = other.roundValue history round player := by
  by_cases hpass : game.Passes round.ballot
  · simp only [Profile.roundValue, Round.payoff, if_pos hpass]
  · have hnext := completed_rejection_isLive hlive round hcomplete hpass
    simp only [Profile.roundValue, Round.payoff, if_neg hpass, hsame.value player _ hnext]

/-- Payoff equality after completing any legal voting prefix on a fixed offer. -/
theorem Profile.SameLegalActions.votingRoundValue {game : Game} {profile other : Profile game}
    (hsame : profile.SameLegalActions other)
    {history : History game} (hlive : history.toPublic.IsLive)
    (draw : game.Draw) (offer : game.Offer) {remaining : List game.Player} {ballot : game.Ballot}
    (hprefix : game.IsVotingPrefix remaining ballot) (player : game.Player) :
    profile.roundValue history (profile.votingRound history draw offer remaining ballot) player =
      other.roundValue history (other.votingRound history draw offer remaining ballot) player := by
  rw [← hsame.votingRound hlive draw offer hprefix]
  exact hsame.roundValue hlive _ (profile.collectVotes_isSome_of_isVotingPrefix hprefix) player

/-- Payoff equality after recognition at a live history. -/
theorem Profile.SameLegalActions.roundValue_of_playRound {game : Game}
    {profile other : Profile game} (hsame : profile.SameLegalActions other)
    (player : game.Player) (history : History game) (hlive : history.toPublic.IsLive)
    (draw : game.Draw) :
    profile.roundValue history (profile.playRound history draw) player =
      other.roundValue history (other.playRound history draw) player := by
  unfold Profile.playRound
  rw [hsame.1 history hlive draw]
  exact hsame.votingRoundValue hlive draw _ (game.empty_isVotingPrefix) player

/-- A unilateral deviation can be reused against a legally equivalent baseline. -/
private theorem Profile.SameLegalActions.deviation {game : Game}
    {profile other : Profile game} (hsame : profile.SameLegalActions other)
    {deviation : Profile game} {player : game.Player}
    (hdev : deviation.DeviatesOnly profile player) :
    ∃ otherDeviation : Profile game,
      otherDeviation.DeviatesOnly other player ∧ deviation.SameLegalActions otherDeviation := by
  let otherDeviation : Profile game :=
    { offer := fun history draw =>
        if game.proposer draw = player then deviation.offer history draw
        else other.offer history draw
      vote := fun history draw offer ballot voter =>
        if voter = player then deviation.vote history draw offer ballot voter
        else other.vote history draw offer ballot voter }
  refine ⟨otherDeviation, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro history draw hne
    simp [otherDeviation, hne]
  · intro history draw offer ballot voter hne
    simp [otherDeviation, hne]
  · intro history hlive draw
    by_cases hself : game.proposer draw = player
    · simp [otherDeviation, hself]
    · rw [hdev.1 history draw hself, hsame.1 history hlive draw]
      simp [otherDeviation, hself]
  · intro history hlive draw offer voter remaining ballot hprefix
    by_cases hself : voter = player
    · simp [otherDeviation, hself]
    · rw [hdev.2 history draw offer ballot voter hself,
        hsame.2 history hlive draw offer voter remaining ballot hprefix]
      simp [otherDeviation, hself]

/-- The legal subgame inequalities transfer across changes to actions outside the game tree. -/
theorem Profile.SameLegalActions.isLegalSubgamePerfect {game : Game}
    {profile other : Profile game} (hsame : profile.SameLegalActions other)
    (hperfect : IsSubgamePerfect other) : profile.IsLegalSubgamePerfect := by
  constructor
  · intro player deviation hdev history hlive
    obtain ⟨otherDeviation, hother, hdevsame⟩ := hsame.deviation hdev
    calc
      _ = otherDeviation.value player history := hdevsame.value player history hlive
      _ ≤ other.value player history := hperfect.beforeRecognition player otherDeviation hother _
      _ = _ := (hsame.value player history hlive).symm
  · intro player deviation hdev history hlive draw
    obtain ⟨otherDeviation, hother, hdevsame⟩ := hsame.deviation hdev
    calc
      _ = otherDeviation.roundValue history (otherDeviation.playRound history draw) player :=
        hdevsame.roundValue_of_playRound player history hlive draw
      _ ≤ other.roundValue history (other.playRound history draw) player :=
        hperfect.afterRecognition player otherDeviation hother history draw
      _ = _ := (hsame.roundValue_of_playRound player history hlive draw).symm
  · intro player deviation hdev history hlive draw offer remaining ballot hprefix
    obtain ⟨otherDeviation, hother, hdevsame⟩ := hsame.deviation hdev
    calc
      _ = otherDeviation.roundValue history
          (otherDeviation.votingRound history draw offer remaining ballot) player :=
        hdevsame.votingRoundValue hlive draw offer hprefix player
      _ ≤ other.roundValue history (other.votingRound history draw offer remaining ballot) player :=
        hperfect.duringVoting player otherDeviation hother history draw offer remaining ballot
      _ = _ := (hsame.votingRoundValue hlive draw offer hprefix player).symm

end

end Bargaining.BaronFerejohn
