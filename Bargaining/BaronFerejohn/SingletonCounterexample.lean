import Bargaining.BaronFerejohn.Proposition3

/-!
# Observation on extending the game to one legislator

With one legislator and an undiscounted payoff, the proposer can offer zero in the
first session and one thereafter. Cutoff voting rejects zero and approves one.
Every continuation before recognition has value one, so stationarity of session
values alone allows delay. Requiring stationarity of proposal actions excludes
this example.
-/

namespace Bargaining.BaronFerejohn

open scoped BigOperators

noncomputable section

/-- A one-member legislature with no discounting. -/
def singletonDelayGame : Game where
  n := 1
  n_pos := Nat.zero_lt_one
  delta := 1
  delta_nonneg := zero_le_one
  delta_le_one := le_rfl

private theorem singletonDelayGame_fairValue : singletonDelayGame.fairValue = 1 := by
  norm_num [Game.fairValue, singletonDelayGame]

private theorem singletonDelayGame_discountedFairValue :
    singletonDelayGame.delta * singletonDelayGame.fairValue = 1 := by
  rw [singletonDelayGame_fairValue]
  norm_num [singletonDelayGame]

private def singletonDelayOffer (history : PublicHistory singletonDelayGame) :
    singletonDelayGame.Offer := by
  refine ⟨fun _ => if history.isEmpty then 0 else 1, ?_, ?_⟩
  · intro player
    split <;> simp
  · cases history <;> simp [singletonDelayGame]

/-- The proposer offers zero initially, then one, and votes at the fair cutoff. -/
def singletonDelayProfile : PureProfile singletonDelayGame where
  offer := fun history _ => singletonDelayOffer history
  vote := fun _ _ offer _ player => singletonDelayGame.thresholdVote offer player

private theorem singletonDelayProfile_offer_nil (draw : singletonDelayGame.Draw)
    (player : singletonDelayGame.Player) :
    (singletonDelayProfile.toFull.offer [] draw).val player = 0 := rfl

private theorem singletonDelayProfile_offer_cons (round : Round singletonDelayGame)
    (history : History singletonDelayGame) (draw : singletonDelayGame.Draw)
    (player : singletonDelayGame.Player) :
    (singletonDelayProfile.toFull.offer (round :: history) draw).val player = 1 := rfl

/-- Voting follows the cutoff after every history and prefix. -/
theorem singletonDelayProfile_votes : singletonDelayProfile.toFull.VotesAtFairPrice :=
  fun _ _ _ _ _ => rfl

/-- The backward voting refinement holds at all proposals, including away from realized play. -/
theorem singletonDelayProfile_refinedVoting :
    singletonDelayProfile.toFull.RefinedVoting (fun _ => singletonDelayGame.fairValue) :=
  singletonDelayProfile_votes.refinedVoting

/-- The first offer fails for every draw. -/
theorem singletonDelayProfile_rejects_initial (draw : singletonDelayGame.Draw) :
    ¬ singletonDelayGame.Passes (singletonDelayProfile.toFull.playRound [] draw).ballot := by
  rw [Profile.passes_iff_supporters singletonDelayProfile_refinedVoting.cutoffVoting]
  have hsupport :
      singletonDelayGame.supporters (fun _ => singletonDelayGame.fairValue)
        (singletonDelayProfile.toFull.offer [] draw) = ∅ := by
    ext player
    norm_num [Game.supporters, singletonDelayGame_discountedFairValue,
      singletonDelayProfile_offer_nil]
  rw [hsupport]
  norm_num [Game.quota, singletonDelayGame]

/-- Any new offer after a past session is adopted. -/
theorem singletonDelayProfile_passes_after_round (round : Round singletonDelayGame)
    (history : History singletonDelayGame) (draw : singletonDelayGame.Draw) :
    singletonDelayGame.Passes
      (singletonDelayProfile.toFull.playRound (round :: history) draw).ballot := by
  rw [Profile.passes_iff_supporters singletonDelayProfile_refinedVoting.cutoffVoting]
  have hsupport :
      singletonDelayGame.supporters (fun _ => singletonDelayGame.fairValue)
        (singletonDelayProfile.toFull.offer (round :: history) draw) = Finset.univ := by
    ext player
    simp [Game.supporters, singletonDelayGame_discountedFairValue,
      singletonDelayProfile_offer_cons]
  rw [hsupport, Finset.card_univ]
  change 1 ≤ Fintype.card (Fin 1)
  simp

private theorem singletonDelayProfile_truncated_cons (player : singletonDelayGame.Player)
    (horizon : ℕ) (round : Round singletonDelayGame) (history : History singletonDelayGame) :
    singletonDelayProfile.toFull.truncatedPayoff player (horizon + 1) (round :: history) = 1 := by
  rw [Profile.truncatedPayoff]
  have hdraw (draw : singletonDelayGame.Draw) :
      (singletonDelayProfile.toFull.playRound (round :: history) draw).payoff player
        (singletonDelayProfile.toFull.truncatedPayoff player horizon
          (singletonDelayProfile.toFull.playRound (round :: history) draw :: round :: history)) =
        1 := by
    rw [Round.payoff, if_pos (singletonDelayProfile_passes_after_round round history draw)]
    rfl
  simpa only [hdraw] using singletonDelayGame.average_const 1

private theorem singletonDelayProfile_truncated_two (player : singletonDelayGame.Player)
    (history : History singletonDelayGame) :
    singletonDelayProfile.toFull.truncatedPayoff player 2 history = 1 := by
  cases history with
  | nil =>
      rw [show (2 : ℕ) = 1 + 1 from rfl, Profile.truncatedPayoff]
      have hdraw (draw : singletonDelayGame.Draw) :
          (singletonDelayProfile.toFull.playRound [] draw).payoff player
            (singletonDelayProfile.toFull.truncatedPayoff player 1
              [singletonDelayProfile.toFull.playRound [] draw]) = 1 := by
        rw [Round.payoff, if_neg (singletonDelayProfile_rejects_initial draw),
          singletonDelayProfile_truncated_cons player 0]
        norm_num [singletonDelayGame]
      simpa only [hdraw] using singletonDelayGame.average_const 1
  | cons round history =>
      exact singletonDelayProfile_truncated_cons player 1 round history

private theorem singletonDelayGame.value_le_one (profile : Profile singletonDelayGame)
    (player : singletonDelayGame.Player) (history : History singletonDelayGame) :
    profile.value player history ≤ 1 :=
  ciSup_le fun horizon => profile.truncatedPayoff_le_one player horizon history

/-- Starting any session has value one, including before the initial zero offer. -/
theorem singletonDelayProfile_value (player : singletonDelayGame.Player)
    (history : History singletonDelayGame) :
    singletonDelayProfile.toFull.value player history = 1 := by
  apply le_antisymm (singletonDelayGame.value_le_one _ _ _)
  have hbdd : BddAbove (Set.range fun horizon : ℕ =>
      singletonDelayProfile.toFull.truncatedPayoff player horizon history) :=
    ⟨1, fun _ ⟨horizon, heq⟩ => heq ▸
      singletonDelayProfile.toFull.truncatedPayoff_le_one player horizon history⟩
  rw [← singletonDelayProfile_truncated_two player history]
  exact le_ciSup hbdd 2

/-- The value after recognizing the proposer is one as well. -/
theorem singletonDelayProfile_roundValue (player : singletonDelayGame.Player)
    (history : History singletonDelayGame) (draw : singletonDelayGame.Draw) :
    singletonDelayProfile.toFull.roundValue history
      (singletonDelayProfile.toFull.playRound history draw) player = 1 := by
  cases history with
  | nil =>
      rw [Profile.roundValue, Round.payoff, if_neg (singletonDelayProfile_rejects_initial draw),
        singletonDelayProfile_value]
      norm_num [singletonDelayGame]
  | cons round history =>
      rw [Profile.roundValue, Round.payoff,
        if_pos (singletonDelayProfile_passes_after_round round history draw)]
      rfl

/-- The continuation value at an offer and vote prefix is independent of prior sessions. -/
theorem singletonDelayProfile_votingRoundValue_eq (player : singletonDelayGame.Player)
    (left right : History singletonDelayGame) (firstDraw secondDraw : singletonDelayGame.Draw)
    (offer : singletonDelayGame.Offer) (remaining : List singletonDelayGame.Player)
    (ballot : singletonDelayGame.Ballot) :
    singletonDelayProfile.toFull.roundValue left
        (singletonDelayProfile.toFull.votingRound left firstDraw offer remaining ballot) player =
      singletonDelayProfile.toFull.roundValue right
        (singletonDelayProfile.toFull.votingRound right secondDraw offer remaining ballot)
        player := by
  have hcollect (remaining : List singletonDelayGame.Player) (ballot : singletonDelayGame.Ballot) :
      singletonDelayProfile.toFull.collectVotes left firstDraw offer remaining ballot =
        singletonDelayProfile.toFull.collectVotes right secondDraw offer remaining ballot := by
    induction remaining generalizing ballot with
    | nil => rfl
    | cons voter remaining ih =>
        simp only [Profile.collectVotes]
        exact ih _
  simp only [Profile.roundValue, singletonDelayProfile_value, Round.payoff,
    Profile.votingRound, hcollect]

/-- The example is subgame perfect even allowing deviations using full information. -/
theorem singletonDelayProfile_full_isSubgamePerfect :
    IsSubgamePerfect singletonDelayProfile.toFull := by
  constructor
  · intro player deviation _ history
    rw [singletonDelayProfile_value]
    exact singletonDelayGame.value_le_one deviation player history
  · intro player deviation _ history draw
    rw [singletonDelayProfile_roundValue, Profile.roundValue, Round.payoff]
    split
    · exact (deviation.playRound history draw).offer.share_le_one player
    · change (1 : ℝ) * deviation.value player (deviation.playRound history draw :: history) ≤ 1
      simpa only [one_mul] using singletonDelayGame.value_le_one deviation player _
  · intro player deviation hdev history draw offer remaining ballot
    unfold Profile.roundValue
    rw [singletonDelayProfile_value, ← singletonDelayGame_fairValue]
    have hcontinue : deviation.value player
        (deviation.votingRound history draw offer remaining ballot :: history) ≤
          singletonDelayGame.fairValue := by
      rw [singletonDelayGame_fairValue]
      exact singletonDelayGame.value_le_one deviation player _
    exact ((deviation.votingRound history draw offer remaining ballot).payoff_mono player
      hcontinue).trans (Profile.voting_optimal singletonDelayProfile_votes
        hdev history draw offer remaining ballot)

/-- Stationary session values, public pure subgame perfection and refined voting
are compatible with rejection in the first session at the singleton endpoint. -/
theorem singleton_delay_counterexample :
    ∃ (game : Game) (profile : PureProfile game),
      game.n = 1 ∧ game.delta = 1 ∧ profile.IsSubgamePerfect ∧
      profile.toFull.StationaryValues (fun _ => game.fairValue) ∧
      profile.toFull.RefinedVoting (fun _ => game.fairValue) ∧
      ∀ draw, ¬ game.Passes (profile.toFull.playRound [] draw).ballot := by
  refine ⟨singletonDelayGame, singletonDelayProfile, rfl, rfl,
    PureProfile.isSubgamePerfect_of_full singletonDelayProfile_full_isSubgamePerfect, ?_,
    singletonDelayProfile_refinedVoting, singletonDelayProfile_rejects_initial⟩
  intro player history
  rw [singletonDelayProfile_value, singletonDelayGame_fairValue]

/-- The one-member extension can reject the first offer even with stationary values
at all the corresponding subgames and the same voting refinement. -/
theorem singleton_valueStationarity_counterexample :
    ∃ (game : Game) (profile : PureProfile game), game.n = 1 ∧ game.delta = 1 ∧
      profile.IsSubgamePerfect ∧ profile.toFull.ValueStationaryRefined ∧
        ∀ draw, ¬ game.Passes (profile.toFull.playRound [] draw).ballot := by
  refine ⟨singletonDelayGame, singletonDelayProfile, rfl, rfl,
    PureProfile.isSubgamePerfect_of_full singletonDelayProfile_full_isSubgamePerfect,
    ?_, singletonDelayProfile_rejects_initial⟩
  refine ⟨⟨fun _ => singletonDelayGame.fairValue, ?_, ?_⟩, ?_, ?_⟩
  · intro player history _
    rw [singletonDelayProfile_value, singletonDelayGame_fairValue]
  · exact fun history _ => singletonDelayProfile_refinedVoting history
  · intro player history _ draw
    rw [singletonDelayProfile_roundValue, singletonDelayProfile_roundValue]
  · intro player history _ draw offer remaining ballot _
    exact singletonDelayProfile_votingRoundValue_eq player history [] draw draw
      offer remaining ballot

/-- Value stationarity in the extension to every positive odd size can coexist with
offers outside the form characterized for legislatures of at least three members. -/
theorem not_paper_proposition3_under_unqualified_valueStationarity :
    ¬ ∀ (game : Game), Odd game.n → ∀ profile : PureProfile game,
      (profile.IsSubgamePerfect ∧ profile.toFull.ValueStationaryRefined) ↔
        profile.toFull.PaperForm := by
  intro hclaim
  obtain ⟨game, profile, hn, _, hspe, hstationary, hreject⟩ :=
    singleton_valueStationarity_counterexample
  have hodd : Odd game.n := by rw [hn]; exact ⟨0, rfl⟩
  have hform := (hclaim game hodd profile).mp ⟨hspe, hstationary⟩
  have hlive : (History.toPublic ([] : History game)).IsLive := by
    simp [History.toPublic, PublicHistory.IsLive]
  exact hreject 1 (hform.immediate_agreement_and_values.1 [] hlive 1)

end

end Bargaining.BaronFerejohn
