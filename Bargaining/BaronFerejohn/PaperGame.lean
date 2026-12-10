import Bargaining.BaronFerejohn.ConverseBase

/-!
# Public histories in the closed-rule Baron–Ferejohn game

Baron and Ferejohn (1989), pp. 1183–1186, specify recognition of one legislator,
an immediate vote on the proposal without amendments, and a fixed voting order
with each vote observed as it is cast. This file relates the resulting public
game to the permutation representation in `Basic`.

The pure game gives players the identity of the recognized legislator. A separate
chance decomposition interprets the additional randomness as a private proposal
lottery. The paper's voting refinement is separate from subgame perfection.
-/

namespace Bargaining.BaronFerejohn

open scoped BigOperators

noncomputable section

/-- One completed public round records the recognized player, offer and votes. -/
structure PublicRound (game : Game) where
  proposer : game.Player
  offer : game.Offer
  ballot : game.Ballot

/-- Public histories list the latest round first. -/
abbrev PublicHistory (game : Game) := List (PublicRound game)

/-- Project the permutation draw to the identity of the recognized player. -/
def Round.toPublic {game : Game} (round : Round game) : PublicRound game :=
  ⟨game.proposer round.draw, round.offer, round.ballot⟩

/-- Forget the nonpublic components of all previous draws. -/
def History.toPublic {game : Game} (history : History game) : PublicHistory game :=
  history.map Round.toPublic

/-- A representative draw for each possible public recognition outcome. -/
def Game.drawFor (game : Game) (proposer : game.Player) : game.Draw :=
  Equiv.swap (game.proposer 1) proposer

/-- The representative draw recognizes the specified player. -/
@[simp] theorem Game.proposer_drawFor (game : Game) (proposer : game.Player) :
    game.proposer (game.drawFor proposer) = proposer := by
  exact Equiv.swap_apply_left (game.proposer 1) proposer

private def PublicRound.toFull {game : Game} (round : PublicRound game) : Round game :=
  ⟨game.drawFor round.proposer, round.offer, round.ballot⟩

/-- Every public history has a representative in the permutation representation. -/
def PublicHistory.toFull {game : Game} (history : PublicHistory game) : History game :=
  history.map PublicRound.toFull

/-- Lifting and projecting recovers the original public history. -/
@[simp] theorem PublicHistory.toPublic_toFull {game : Game} (history : PublicHistory game) :
    history.toFull.toPublic = history := by
  induction history with
  | nil => rfl
  | cons round history ih =>
      change round.toFull.toPublic :: (PublicHistory.toFull history).toPublic = round :: history
      cases round
      simp [PublicRound.toFull, Round.toPublic, ih]

/-- At a continuation node, all earlier votes were completed and all proposals rejected. -/
def PublicHistory.IsLive {game : Game} (history : PublicHistory game) : Prop :=
  ∀ round ∈ history, (∀ voter, (round.ballot voter).isSome) ∧ ¬ game.Passes round.ballot

/-- The game starts with an empty history. -/
@[simp] theorem PublicHistory.nil_isLive (game : Game) :
    PublicHistory.IsLive ([] : PublicHistory game) := by
  simp [PublicHistory.IsLive]

/-- The uncast voters form a suffix of the fixed voting order. Exactly the
members preceding that suffix have announced a vote. -/
def Game.IsVotingPrefix (game : Game) (remaining : List game.Player) (ballot : game.Ballot) :
    Prop :=
  (∃ count ≤ game.n, remaining = (List.finRange game.n).drop count) ∧
  ∀ voter, (ballot voter).isSome ↔ voter ∉ remaining

/-- Initially nobody has announced a vote. -/
theorem Game.empty_isVotingPrefix (game : Game) :
    game.IsVotingPrefix (List.finRange game.n) (fun _ => none) := by
  exact ⟨⟨0, Nat.zero_le _, rfl⟩, fun voter => by simp [List.mem_finRange voter]⟩

/-- The public payoff from accepting an offer now or continuing after a rejection. -/
def PublicRound.payoff {game : Game} (round : PublicRound game) (player : game.Player)
    (continuation : ℝ) : ℝ :=
  if game.Passes round.ballot then round.offer.val player else game.delta * continuation

/-- Adoption ends the game and rejection records the round and restarts recognition. -/
def PublicRound.nextHistory {game : Game} (round : PublicRound game)
    (history : PublicHistory game) : Option (PublicHistory game) :=
  if game.Passes round.ballot then none else some (round :: history)

/-- The history projection commutes with the adoption/rejection transition. -/
theorem Round.toPublic_nextHistory {game : Game} (round : Round game) (history : History game) :
    round.toPublic.nextHistory history.toPublic =
      (if game.Passes round.ballot then none else some (round :: history)).map
        History.toPublic := by
  by_cases hpass : game.Passes round.ballot <;>
    simp [PublicRound.nextHistory, Round.toPublic, hpass, History.toPublic]

/-- Equal-weight expectation over recognized players, the only chance move of the pure game. -/
def Game.recognitionAverage (game : Game) (payoff : game.Player → ℝ) : ℝ :=
  (∑ player, payoff player) / (game.n : ℝ)

/-- The recognition marginal of the uniform permutation is the uniform player draw. -/
theorem Game.average_proposer (game : Game) (payoff : game.Player → ℝ) :
    game.average (fun draw => payoff (game.proposer draw)) = game.recognitionAverage payoff := by
  exact game.average_by_proposer payoff

/-- Condition the permutation draw on which legislator was recognized. -/
abbrev Game.RecognitionDraw (game : Game) (proposer : game.Player) :=
  {draw : game.Draw // game.proposer draw = proposer}

/-- A uniform draw from the permutations with the given first player. -/
def Game.conditionalAverage (game : Game) (proposer : game.Player)
    (payoff : game.RecognitionDraw proposer → ℝ) : ℝ :=
  (∑ draw, payoff draw) / Fintype.card (game.RecognitionDraw proposer)

private theorem Game.recognitionDraw_card_ne_zero (game : Game) (proposer : game.Player) :
    (Fintype.card (game.RecognitionDraw proposer) : ℝ) ≠ 0 := by
  letI : Nonempty (game.RecognitionDraw proposer) :=
    ⟨⟨game.drawFor proposer, game.proposer_drawFor proposer⟩⟩
  exact_mod_cast (Fintype.card_ne_zero : Fintype.card (game.RecognitionDraw proposer) ≠ 0)

/-- The fraction of permutations with a specified first player is the recognition probability. -/
theorem Game.recognitionDraw_weight (game : Game) (proposer : game.Player) :
    (Fintype.card (game.RecognitionDraw proposer) : ℝ) / Fintype.card game.Draw =
      1 / (game.n : ℝ) := by
  change _ = game.fairValue
  rw [← game.uniform_recognition proposer]
  unfold Game.average
  congr 1
  calc
    _ = ∑ _ : game.RecognitionDraw proposer, (1 : ℝ) := by simp
    _ = ∑ draw, if game.proposer draw = proposer then 1 else 0 := by
      rw [← Finset.sum_filter (s := Finset.univ)
        (fun draw : game.Draw => game.proposer draw = proposer) (fun _ => (1 : ℝ))]
      simpa only [Finset.subtype_univ] using
        (Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
          (p := fun draw : game.Draw => game.proposer draw = proposer) (fun _ => (1 : ℝ)))

/-- The uniform permutation is equivalent in expectation to public recognition followed by
a uniform private draw conditional on the recognized legislator. -/
theorem Game.average_eq_recognition_conditional (game : Game) (payoff : game.Draw → ℝ) :
    game.average payoff =
      game.recognitionAverage (fun proposer => game.conditionalAverage proposer
        (fun draw => payoff draw.val)) := by
  unfold Game.average Game.recognitionAverage
  rw [← Fintype.sum_fiberwise game.proposer payoff, Finset.sum_div, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro proposer _
  calc
    _ = game.conditionalAverage proposer (fun draw => payoff draw.val) *
        ((Fintype.card (game.RecognitionDraw proposer) : ℝ) / Fintype.card game.Draw) := by
      unfold Game.conditionalAverage
      rw [div_mul_div_cancel₀ (game.recognitionDraw_card_ne_zero proposer)]
    _ = _ := by
      rw [game.recognitionDraw_weight, mul_one_div]

/-- Invitations in the canonical proposal lottery are the winning coalition minus its proposer. -/
def Game.invitedVoters (game : Game) (draw : game.Draw) : Finset game.Player :=
  (game.coalition draw).erase (game.proposer draw)

/-- Every half-sized subset of the other legislators is an eligible invitation set. -/
def Game.invitationChoices (game : Game) (proposer : game.Player) : Finset (Finset game.Player) :=
  (Finset.univ.erase proposer).powersetCard (game.n / 2)

/-- The number of eligible invitation sets is the corresponding binomial coefficient. -/
theorem Game.invitationChoices_card (game : Game) (proposer : game.Player) :
    (game.invitationChoices proposer).card = (game.n - 1).choose (game.n / 2) := by
  rw [invitationChoices, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

private theorem Game.coalition_contains_proposer (game : Game) (draw : game.Draw) :
    game.proposer draw ∈ game.coalition draw := by
  refine Finset.mem_map.mpr ⟨game.proposer 1, ?_, rfl⟩
  exact Finset.mem_map.mpr ⟨⟨0, by simp [Game.quota]⟩, Finset.mem_univ _, rfl⟩

/-- The canonical lottery always selects an eligible invitation set. -/
theorem Game.invitedVoters_mem_choices (game : Game) (draw : game.Draw) :
    game.invitedVoters draw ∈ game.invitationChoices (game.proposer draw) := by
  apply Finset.mem_powersetCard.mpr
  constructor
  · intro voter hmem
    simp only [invitedVoters, Finset.mem_erase, Finset.mem_univ, and_true] at hmem ⊢
    exact hmem.1
  · rw [invitedVoters, Finset.card_erase_of_mem (game.coalition_contains_proposer draw)]
    have hcard : (game.coalition draw).card = game.quota := by simp [Game.coalition]
    rw [hcard, Game.quota]
    omega

private theorem Game.proposer_relabel (game : Game) (relabel draw : game.Draw) :
    game.proposer (relabel * draw) = relabel (game.proposer draw) := rfl

private theorem Game.invitedVoters_relabel (game : Game) (relabel draw : game.Draw) :
    game.invitedVoters (relabel * draw) = (game.invitedVoters draw).map relabel.toEmbedding := by
  calc
    _ = ((game.coalition draw).map relabel.toEmbedding).erase (relabel (game.proposer draw)) := by
      unfold invitedVoters Game.coalition
      simp only [Finset.map_map, game.proposer_relabel]
      rfl
    _ = _ := (Finset.map_erase relabel.toEmbedding _ _).symm

private theorem exists_relabel_invitation {α : Type*} [Finite α]
    (proposer : α) {first second : Finset α} (hcard : first.card = second.card)
    (hfirst : proposer ∉ first) (hsecond : proposer ∉ second) :
    ∃ relabel : Equiv.Perm α, relabel proposer = proposer ∧
      first.map relabel.toEmbedding = second := by
  classical
  letI := Fintype.ofFinite α
  let equiv := Finset.equivOfCardEq hcard
  let extend := equiv.extendSubtype
  have hextend : extend proposer ∉ second := equiv.extendSubtype_not_mem proposer hfirst
  let relabel := Equiv.swap (extend proposer) proposer * extend
  refine ⟨relabel, Equiv.swap_apply_left _ _, ?_⟩
  apply Finset.eq_of_subset_of_card_le _ (by simpa using hcard.ge)
  intro voter hmem
  obtain ⟨old, hold, rfl⟩ := Finset.mem_map.mp hmem
  have hnew : extend old ∈ second := equiv.extendSubtype_mem old hold
  have hne1 : extend old ≠ extend proposer := fun heq => hextend (heq ▸ hnew)
  have hne2 : extend old ≠ proposer := fun heq => hsecond (heq ▸ hnew)
  change (Equiv.swap (extend proposer) proposer) (extend old) ∈ second
  rwa [Equiv.swap_apply_of_ne_of_ne hne1 hne2]

/-- The probability of drawing a specified set of other legislators when the recognized
legislator is already known. -/
def Game.invitationProbability (game : Game) (proposer : game.Player)
    (invited : Finset game.Player) : ℝ :=
  game.conditionalAverage proposer
    (fun draw => if game.invitedVoters draw.val = invited then 1 else 0)

private theorem Game.invitationProbability_eq (game : Game) (proposer : game.Player)
    {first second : Finset game.Player} (hfirst : first ∈ game.invitationChoices proposer)
    (hsecond : second ∈ game.invitationChoices proposer) :
    game.invitationProbability proposer first = game.invitationProbability proposer second := by
  obtain ⟨hfirstSub, hfirstCard⟩ := Finset.mem_powersetCard.mp hfirst
  obtain ⟨hsecondSub, hsecondCard⟩ := Finset.mem_powersetCard.mp hsecond
  have hnot (invited : Finset game.Player) (hsub : invited ⊆ Finset.univ.erase proposer) :
      proposer ∉ invited := fun hmem => Finset.notMem_erase _ _ (hsub hmem)
  obtain ⟨relabel, hfix, hmap⟩ := exists_relabel_invitation proposer
    (hfirstCard.trans hsecondCard.symm) (hnot _ hfirstSub) (hnot _ hsecondSub)
  let relabelDraw : game.RecognitionDraw proposer ≃ game.RecognitionDraw proposer :=
    Equiv.subtypeEquiv (Equiv.mulLeft relabel) fun draw => by
      change game.proposer draw = proposer ↔ game.proposer (relabel * draw) = proposer
      rw [game.proposer_relabel]
      exact ⟨fun h => by rw [h, hfix], fun h => relabel.injective (h.trans hfix.symm)⟩
  unfold invitationProbability conditionalAverage
  congr 1
  apply Fintype.sum_equiv relabelDraw
  intro draw
  change (if game.invitedVoters draw.val = first then (1 : ℝ) else 0) =
    if game.invitedVoters (relabel * draw.val) = second then 1 else 0
  simp only [game.invitedVoters_relabel, ← hmap,
    (Finset.map_injective relabel.toEmbedding).eq_iff]

/-- Conditional on the proposer, the invitation set is uniform over the subsets of the
other legislators of the required size. For odd `n`, that size is `(n - 1) / 2`. -/
theorem Game.invitationProbability_uniform (game : Game) (proposer : game.Player)
    (invited : Finset game.Player) (heligible : invited ∈ game.invitationChoices proposer) :
    game.invitationProbability proposer invited = 1 / ((game.n - 1).choose (game.n / 2) : ℝ) := by
  have htotal : ∑ chosen ∈ game.invitationChoices proposer,
      game.invitationProbability proposer chosen = 1 := by
    simp only [Game.invitationProbability, Game.conditionalAverage, ← Finset.sum_div]
    rw [Finset.sum_comm]
    have hcast (draw : game.RecognitionDraw proposer) :
        game.invitedVoters draw.val ∈ game.invitationChoices proposer := by
      simpa [draw.property] using game.invitedVoters_mem_choices draw.val
    simp only [Finset.sum_ite_eq, hcast, if_true, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, mul_one, div_self (game.recognitionDraw_card_ne_zero proposer)]
  rw [Finset.sum_congr rfl (fun chosen hchosen =>
    game.invitationProbability_eq proposer hchosen heligible), Finset.sum_const,
    nsmul_eq_mul] at htotal
  rw [← game.invitationChoices_card]
  refine (eq_div_iff ?_).mpr (by simpa only [mul_comm] using htotal)
  exact_mod_cast (Finset.card_pos.mpr ⟨invited, heligible⟩).ne'

private def Game.invitationOffsets (game : Game) : Fin (game.n / 2) ↪ game.Player :=
  (Fin.succEmb _).trans (Fin.castLEEmb (by have := game.n_pos; omega))

/-- The rule in note 16 invites the next `n / 2` legislators cyclically after the proposer. -/
def Game.balancedInvitations (game : Game) (proposer : game.Player) : Finset game.Player :=
  letI : NeZero game.n := ⟨game.n_pos.ne'⟩
  Finset.univ.map (game.invitationOffsets.trans (Equiv.addLeft proposer).toEmbedding)

/-- Each proposer invites exactly the required number of other legislators. -/
theorem Game.balancedInvitations_mem_choices (game : Game) (proposer : game.Player) :
    game.balancedInvitations proposer ∈ game.invitationChoices proposer := by
  letI : NeZero game.n := ⟨game.n_pos.ne'⟩
  apply Finset.mem_powersetCard.mpr
  constructor
  · intro voter hvoter
    obtain ⟨offset, _, hlabel⟩ := Finset.mem_map.mp hvoter
    change proposer + game.invitationOffsets offset = voter at hlabel
    apply Finset.mem_erase.mpr
    refine ⟨fun heq => ?_, Finset.mem_univ _⟩
    have hzero : game.invitationOffsets offset = 0 :=
      add_left_cancel ((hlabel.trans heq).trans (add_zero proposer).symm)
    have hindex := congrArg Fin.val hzero
    change offset.val + 1 = 0 at hindex
    omega
  · simp [balancedInvitations]

/-- Every legislator is invited by exactly `n / 2` proposers under the cyclic rule. -/
theorem Game.balancedInvitations_incoming (game : Game) (player : game.Player) :
    (Finset.univ.filter (fun proposer => player ∈ game.balancedInvitations proposer)).card =
      game.n / 2 := by
  letI : NeZero game.n := ⟨game.n_pos.ne'⟩
  let inviters := Finset.univ.map
    (game.invitationOffsets.trans (Equiv.subLeft player).toEmbedding)
  have hset : Finset.univ.filter (fun proposer => player ∈ game.balancedInvitations proposer) =
      inviters := by
    ext proposer
    simp only [balancedInvitations, inviters, Finset.mem_filter, Finset.mem_map,
      Finset.mem_univ, true_and]
    refine exists_congr fun offset => ?_
    change proposer + game.invitationOffsets offset = player ↔
      player - game.invitationOffsets offset = proposer
    rw [eq_comm (a := player - game.invitationOffsets offset), eq_sub_iff_add_eq]
  rw [hset]
  simp [inviters]

/-- A pure strategy profile uses only observations available in the paper's closed rule.
At voting nodes the ballot contains the public prefix of votes. The functions are total;
equilibrium quantifies over the legal subgame roots. -/
@[ext] structure PureProfile (game : Game) where
  offer : PublicHistory game → game.Player → game.Offer
  vote : PublicHistory game → game.Player → game.Offer → game.Ballot → game.Player → Bool

/-- A full profile ignores the extra information if both decisions are constant on public
observation classes. -/
def Profile.IsPublic {game : Game} (profile : Profile game) : Prop :=
  (∀ history otherHistory draw otherDraw, history.toPublic = otherHistory.toPublic →
    game.proposer draw = game.proposer otherDraw →
    profile.offer history draw = profile.offer otherHistory otherDraw) ∧
  ∀ history otherHistory draw otherDraw, history.toPublic = otherHistory.toPublic →
    game.proposer draw = game.proposer otherDraw →
    ∀ offer ballot voter, profile.vote history draw offer ballot voter =
      profile.vote otherHistory otherDraw offer ballot voter

/-- Lift a public pure profile to the full representation by projecting its inputs. -/
def PureProfile.toFull {game : Game} (profile : PureProfile game) : Profile game where
  offer := fun history draw => profile.offer history.toPublic (game.proposer draw)
  vote := fun history draw => profile.vote history.toPublic (game.proposer draw)

/-- Every lifted profile uses only public observations. -/
theorem PureProfile.toFull_isPublic {game : Game} (profile : PureProfile game) :
    profile.toFull.IsPublic := by
  constructor
  · intro history otherHistory draw otherDraw hhistory hproposer
    simp [toFull, hhistory, hproposer]
  · intro history otherHistory draw otherDraw hhistory hproposer offer ballot voter
    simp [toFull, hhistory, hproposer]

private def Profile.atPublicRepresentatives {game : Game} (profile : Profile game) :
    PureProfile game where
  offer := fun history proposer => profile.offer history.toFull (game.drawFor proposer)
  vote := fun history proposer => profile.vote history.toFull (game.drawFor proposer)

/-- A full profile is a lift exactly when it ignores all extra permutation information. -/
theorem Profile.isPublic_iff_exists_toFull {game : Game} (profile : Profile game) :
    profile.IsPublic ↔ ∃ pure : PureProfile game, pure.toFull = profile := by
  constructor
  · intro hpublic
    refine ⟨profile.atPublicRepresentatives, ?_⟩
    cases profile with
    | mk offer vote =>
        change Profile.mk _ _ = Profile.mk _ _
        apply congrArg₂ Profile.mk
        · funext history draw
          exact hpublic.1 _ _ _ _ (by simp) (by simp)
        · funext history draw proposal ballot voter
          exact hpublic.2 _ _ _ _ (by simp) (by simp) proposal ballot voter
  · rintro ⟨profile, rfl⟩
    exact profile.toFull_isPublic

/-- Distinct pure profiles have distinct lifts. -/
theorem PureProfile.toFull_injective {game : Game} :
    Function.Injective (PureProfile.toFull (game := game)) := by
  have hleft : Function.LeftInverse Profile.atPublicRepresentatives
      (PureProfile.toFull (game := game)) := by
    intro profile
    ext history proposer
    · simp [Profile.atPublicRepresentatives, toFull]
    · simp [Profile.atPublicRepresentatives, toFull]
  exact hleft.injective

/-- Complete the voting suffix by recording each vote before calling the next voter. -/
def Game.collectPublicVotes (game : Game) (vote : game.Ballot → game.Player → Bool) :
    List game.Player → game.Ballot → game.Ballot
  | [], ballot => ballot
  | voter :: remaining, ballot =>
      game.collectPublicVotes vote remaining
        (Function.update ballot voter (some (vote ballot voter)))

private theorem Profile.collectVotes_eq_public {game : Game} (profile : Profile game)
    (history : History game) (draw : game.Draw) (offer : game.Offer)
    (vote : game.Ballot → game.Player → Bool)
    (hvote : profile.vote history draw offer = vote)
    (remaining : List game.Player) (ballot : game.Ballot) :
    profile.collectVotes history draw offer remaining ballot =
      game.collectPublicVotes vote remaining ballot := by
  induction remaining generalizing ballot with
  | nil => rfl
  | cons voter remaining ih =>
      rw [Profile.collectVotes, Game.collectPublicVotes, ih, hvote]

/-- Each voter observes the announced votes before adding a vote to the public ballot. -/
def PureProfile.collectVotes {game : Game} (profile : PureProfile game)
    (history : PublicHistory game) (proposer : game.Player) (offer : game.Offer) :
    List game.Player → game.Ballot → game.Ballot :=
  game.collectPublicVotes (profile.vote history proposer offer)

/-- The ballot at the end records exactly the voters who had or were still to cast a vote. -/
theorem PureProfile.collectVotes_isSome {game : Game} (profile : PureProfile game)
    (history : PublicHistory game) (proposer : game.Player) (offer : game.Offer)
    (remaining : List game.Player) (ballot : game.Ballot) (voter : game.Player) :
    (profile.collectVotes history proposer offer remaining ballot voter).isSome ↔
      voter ∈ remaining ∨ (ballot voter).isSome := by
  unfold collectVotes
  induction remaining generalizing ballot with
  | nil => simp [Game.collectPublicVotes]
  | cons next remaining ih =>
      rw [Game.collectPublicVotes, ih]
      by_cases h : voter = next
      · subst next
        simp
      · simp [h, Function.update_of_ne]

/-- Complete the vote on any fixed offer after the given public prefix. -/
def PureProfile.votingRound {game : Game} (profile : PureProfile game)
    (history : PublicHistory game) (proposer : game.Player) (offer : game.Offer)
    (remaining : List game.Player) (ballot : game.Ballot) : PublicRound game :=
  ⟨proposer, offer, profile.collectVotes history proposer offer remaining ballot⟩

/-- The recognized legislator makes a proposal and voting starts with an empty ballot. -/
def PureProfile.playRound {game : Game} (profile : PureProfile game)
    (history : PublicHistory game) (proposer : game.Player) : PublicRound game :=
  profile.votingRound history proposer (profile.offer history proposer) (List.finRange game.n)
    (fun _ => none)

/-- Rejection of a legally completed vote gives another legal history. -/
theorem PureProfile.votingRound_cons_isLive {game : Game} (profile : PureProfile game)
    {history : PublicHistory game} (hlive : history.IsLive)
    (proposer : game.Player) (offer : game.Offer) {remaining : List game.Player}
    {ballot : game.Ballot} (hprefix : game.IsVotingPrefix remaining ballot)
    (hreject : ¬ game.Passes
      (profile.votingRound history proposer offer remaining ballot).ballot) :
    PublicHistory.IsLive
      (profile.votingRound history proposer offer remaining ballot :: history) := by
  intro round hround
  rcases List.mem_cons.mp hround with rfl | hpast
  · refine ⟨fun voter => ?_, hreject⟩
    rw [votingRound, profile.collectVotes_isSome]
    by_cases hcast : voter ∈ remaining
    · exact Or.inl hcast
    · exact Or.inr ((hprefix.2 voter).2 hcast)
  · exact hlive round hpast

/-- A unilateral deviation changes only decisions by the deviator. -/
def PureProfile.DeviatesOnly {game : Game} (deviation baseline : PureProfile game)
    (player : game.Player) : Prop :=
  (∀ history proposer, proposer ≠ player →
    deviation.offer history proposer = baseline.offer history proposer) ∧
  ∀ history proposer offer ballot voter, voter ≠ player →
    deviation.vote history proposer offer ballot voter =
      baseline.vote history proposer offer ballot voter

/-- Lifting preserves and reflects unilateral deviations. -/
theorem PureProfile.toFull_deviatesOnly_iff {game : Game} {deviation baseline : PureProfile game}
    {player : game.Player} :
    deviation.toFull.DeviatesOnly baseline.toFull player ↔
      deviation.DeviatesOnly baseline player := by
  constructor
  · intro hdev
    constructor
    · intro history proposer hne
      simpa [toFull] using hdev.1 history.toFull (game.drawFor proposer) (by simpa using hne)
    · intro history proposer offer ballot voter hne
      simpa [toFull] using hdev.2 history.toFull (game.drawFor proposer) offer ballot voter hne
  · intro hdev
    exact ⟨fun history draw => hdev.1 history.toPublic (game.proposer draw),
      fun history draw => hdev.2 history.toPublic (game.proposer draw)⟩

/-- Ballots agree at every prefix when a pure profile is lifted. -/
theorem PureProfile.toFull_collectVotes {game : Game} (profile : PureProfile game)
    (history : History game) (draw : game.Draw) (offer : game.Offer)
    (remaining : List game.Player) (ballot : game.Ballot) :
    profile.toFull.collectVotes history draw offer remaining ballot =
      profile.collectVotes history.toPublic (game.proposer draw) offer remaining ballot := by
  exact profile.toFull.collectVotes_eq_public history draw offer _ rfl remaining ballot

/-- Completing a vote commutes with projection of the full history. -/
@[simp] theorem PureProfile.toFull_votingRound {game : Game} (profile : PureProfile game)
    (history : History game) (draw : game.Draw) (offer : game.Offer)
    (remaining : List game.Player) (ballot : game.Ballot) :
    (profile.toFull.votingRound history draw offer remaining ballot).toPublic =
      profile.votingRound history.toPublic (game.proposer draw) offer remaining ballot := by
  simp [Round.toPublic, Profile.votingRound, votingRound, toFull_collectVotes]

/-- A complete round commutes with projecting the full history and recognition draw. -/
@[simp] theorem PureProfile.toFull_playRound {game : Game} (profile : PureProfile game)
    (history : History game) (draw : game.Draw) :
    (profile.toFull.playRound history draw).toPublic =
      profile.playRound history.toPublic (game.proposer draw) := by
  unfold Profile.playRound playRound
  rw [toFull_votingRound]
  rfl

/-- Up to a given finite horizon, only agreements within that horizon pay. -/
def PureProfile.truncatedPayoff {game : Game} (profile : PureProfile game) (player : game.Player) :
    ℕ → PublicHistory game → ℝ
  | 0, _ => 0
  | horizon + 1, history => game.recognitionAverage fun proposer =>
      let round := profile.playRound history proposer
      round.payoff player (truncatedPayoff profile player horizon (round :: history))

/-- The infinite-horizon value is the supremum of the finite-horizon payoffs. -/
def PureProfile.value {game : Game} (profile : PureProfile game) (player : game.Player)
    (history : PublicHistory game) : ℝ :=
  ⨆ horizon : ℕ, profile.truncatedPayoff player horizon history

/-- A completed round is valued using the continuation after that round is rejected. -/
def PureProfile.roundValue {game : Game} (profile : PureProfile game) (history : PublicHistory game)
    (round : PublicRound game) (player : game.Player) : ℝ :=
  round.payoff player (profile.value player (round :: history))

/-- Each finite-horizon payoff agrees after projection to the public observations. -/
@[simp] theorem PureProfile.toFull_truncatedPayoff {game : Game} (profile : PureProfile game)
    (player : game.Player) (horizon : ℕ) (history : History game) :
    profile.toFull.truncatedPayoff player horizon history =
      profile.truncatedPayoff player horizon history.toPublic := by
  induction horizon generalizing history with
  | zero => rfl
  | succ horizon ih =>
      rw [Profile.truncatedPayoff, truncatedPayoff, ← game.average_proposer]
      congr 1
      funext draw
      dsimp only
      rw [ih]
      let round := profile.toFull.playRound history draw
      change round.toPublic.payoff player
        (profile.truncatedPayoff player horizon (round.toPublic :: history.toPublic)) = _
      rw [show round.toPublic = _ from profile.toFull_playRound history draw]

/-- Infinite-horizon payoff agreement follows term by term. -/
@[simp] theorem PureProfile.toFull_value {game : Game} (profile : PureProfile game)
    (player : game.Player) (history : History game) :
    profile.toFull.value player history = profile.value player history.toPublic := by
  simp [Profile.value, value]

/-- Payoffs also agree from a fixed outcome of the current voting round. -/
@[simp] theorem PureProfile.toFull_roundValue {game : Game} (profile : PureProfile game)
    (history : History game) (round : Round game) (player : game.Player) :
    profile.toFull.roundValue history round player =
      profile.roundValue history.toPublic round.toPublic player := by
  rw [Profile.roundValue, PureProfile.roundValue, profile.toFull_value]
  rfl

/-- Subgame perfection in public pure strategies is Nash optimality at each legal recognition,
proposal and voting subgame. Deviations may depend on the entire public history. -/
structure PureProfile.IsSubgamePerfect {game : Game} (profile : PureProfile game) : Prop where
  beforeRecognition : ∀ (player : game.Player) (deviation : PureProfile game),
    deviation.DeviatesOnly profile player →
    ∀ history, history.IsLive → deviation.value player history ≤ profile.value player history
  afterRecognition : ∀ (player : game.Player) (deviation : PureProfile game),
    deviation.DeviatesOnly profile player →
    ∀ history, history.IsLive →
    ∀ proposer, deviation.roundValue history (deviation.playRound history proposer) player ≤
      profile.roundValue history (profile.playRound history proposer) player
  duringVoting : ∀ (player : game.Player) (deviation : PureProfile game),
    deviation.DeviatesOnly profile player →
    ∀ history, history.IsLive →
    ∀ proposer offer remaining ballot, game.IsVotingPrefix remaining ballot →
      deviation.roundValue history
        (deviation.votingRound history proposer offer remaining ballot) player ≤
      profile.roundValue history
        (profile.votingRound history proposer offer remaining ballot) player

/-- Nash inequalities at legal subgame roots in the permutation representation.
Deviations can use all the information of that representation. -/
structure Profile.IsLegalSubgamePerfect {game : Game} (profile : Profile game) : Prop where
  beforeRecognition : ∀ (player : game.Player) (deviation : Profile game),
    deviation.DeviatesOnly profile player →
    ∀ history : History game, history.toPublic.IsLive →
      deviation.value player history ≤ profile.value player history
  afterRecognition : ∀ (player : game.Player) (deviation : Profile game),
    deviation.DeviatesOnly profile player →
    ∀ history : History game, history.toPublic.IsLive →
    ∀ draw, deviation.roundValue history (deviation.playRound history draw) player ≤
      profile.roundValue history (profile.playRound history draw) player
  duringVoting : ∀ (player : game.Player) (deviation : Profile game),
    deviation.DeviatesOnly profile player →
    ∀ history : History game, history.toPublic.IsLive →
    ∀ draw offer remaining ballot, game.IsVotingPrefix remaining ballot →
      deviation.roundValue history
        (deviation.votingRound history draw offer remaining ballot) player ≤
      profile.roundValue history (profile.votingRound history draw offer remaining ballot) player

/-- Subgame inequalities on the total strategy domain imply the inequalities
at legal subgame roots. -/
theorem IsSubgamePerfect.isLegal {game : Game} {profile : Profile game}
    (h : IsSubgamePerfect profile) : profile.IsLegalSubgamePerfect :=
  ⟨fun player deviation hdev history _ => h.beforeRecognition player deviation hdev history,
    fun player deviation hdev history _ => h.afterRecognition player deviation hdev history,
    fun player deviation hdev history _ draw offer remaining ballot _ =>
      h.duringVoting player deviation hdev history draw offer remaining ballot⟩

/-- The corresponding subgame conditions on the full representation with public profiles and
public unilateral deviations, at the same legal subgame roots. -/
structure Profile.IsPublicSubgamePerfect {game : Game} (profile : Profile game) : Prop where
  isPublic : profile.IsPublic
  beforeRecognition : ∀ (player : game.Player) (deviation : Profile game),
    deviation.IsPublic → deviation.DeviatesOnly profile player →
    ∀ history : History game, history.toPublic.IsLive →
      deviation.value player history ≤ profile.value player history
  afterRecognition : ∀ (player : game.Player) (deviation : Profile game),
    deviation.IsPublic → deviation.DeviatesOnly profile player →
    ∀ history : History game, history.toPublic.IsLive →
    ∀ draw, deviation.roundValue history (deviation.playRound history draw) player ≤
      profile.roundValue history (profile.playRound history draw) player
  duringVoting : ∀ (player : game.Player) (deviation : Profile game),
    deviation.IsPublic → deviation.DeviatesOnly profile player →
    ∀ history : History game, history.toPublic.IsLive →
    ∀ draw offer remaining ballot, game.IsVotingPrefix remaining ballot →
      deviation.roundValue history
        (deviation.votingRound history draw offer remaining ballot) player ≤
      profile.roundValue history (profile.votingRound history draw offer remaining ballot) player

/-- The restriction of the permutation model to public strategies has the same subgame
inequalities as the public pure game. -/
theorem PureProfile.isSubgamePerfect_iff {game : Game} (profile : PureProfile game) :
    profile.IsSubgamePerfect ↔ profile.toFull.IsPublicSubgamePerfect := by
  constructor
  · intro h
    refine ⟨profile.toFull_isPublic, ?_, ?_, ?_⟩
    · intro player deviation hpublic hdev history hlive
      obtain ⟨publicDeviation, rfl⟩ := (deviation.isPublic_iff_exists_toFull).mp hpublic
      simpa using h.beforeRecognition player publicDeviation
        (toFull_deviatesOnly_iff.mp hdev) history.toPublic hlive
    · intro player deviation hpublic hdev history hlive draw
      obtain ⟨publicDeviation, rfl⟩ := (deviation.isPublic_iff_exists_toFull).mp hpublic
      simpa using h.afterRecognition player publicDeviation
        (toFull_deviatesOnly_iff.mp hdev) history.toPublic hlive (game.proposer draw)
    · intro player deviation hpublic hdev history hlive draw offer remaining ballot hprefix
      obtain ⟨publicDeviation, rfl⟩ := (deviation.isPublic_iff_exists_toFull).mp hpublic
      simpa using h.duringVoting player publicDeviation
        (toFull_deviatesOnly_iff.mp hdev) history.toPublic hlive
        (game.proposer draw) offer remaining ballot hprefix
  · intro h
    constructor
    · intro player deviation hdev history hlive
      simpa using h.beforeRecognition player deviation.toFull deviation.toFull_isPublic
        (toFull_deviatesOnly_iff.mpr hdev) history.toFull (by simpa using hlive)
    · intro player deviation hdev history hlive proposer
      simpa using h.afterRecognition player deviation.toFull deviation.toFull_isPublic
        (toFull_deviatesOnly_iff.mpr hdev) history.toFull (by simpa using hlive)
        (game.drawFor proposer)
    · intro player deviation hdev history hlive proposer offer remaining ballot hprefix
      simpa using h.duringVoting player deviation.toFull deviation.toFull_isPublic
        (toFull_deviatesOnly_iff.mpr hdev) history.toFull (by simpa using hlive)
        (game.drawFor proposer) offer remaining ballot hprefix

/-- Optimality against full-information deviations in legal subgames implies public
subgame perfection for a pure lift. -/
theorem PureProfile.isSubgamePerfect_of_legal {game : Game} {profile : PureProfile game}
    (h : profile.toFull.IsLegalSubgamePerfect) : profile.IsSubgamePerfect := by
  apply profile.isSubgamePerfect_iff.mpr
  exact ⟨profile.toFull_isPublic, fun player deviation _ => h.beforeRecognition player deviation,
    fun player deviation _ => h.afterRecognition player deviation,
    fun player deviation _ => h.duringVoting player deviation⟩

/-- Subgame perfection on the entire strategy domain also implies public subgame perfection. -/
theorem PureProfile.isSubgamePerfect_of_full {game : Game} {profile : PureProfile game}
    (h : BaronFerejohn.IsSubgamePerfect profile.toFull) : profile.IsSubgamePerfect :=
  isSubgamePerfect_of_legal h.isLegal

private theorem Profile.accepted_deviation_share_le {game : Game}
    {baseline deviation : Profile game}
    {values : game.Player → ℝ} (history : History game) (draw : game.Draw) (offer : game.Offer)
    (hcutoff : ∀ voter,
      (baseline.votingRound history draw offer (List.finRange game.n) (fun _ => none)).ballot
          voter = some (decide (game.delta * values voter ≤ offer.val voter)))
    (hpass : game.quota ≤ (game.supporters values offer).card)
    (hoffer : deviation.offer history draw = offer)
    (hvote : deviation.vote = baseline.vote)
    (hbound : deviation.roundValue history (deviation.playRound history draw)
        (game.proposer draw) ≤
      baseline.roundValue history (baseline.playRound history draw) (game.proposer draw)) :
    offer.val (game.proposer draw) ≤
      baseline.roundValue history (baseline.playRound history draw) (game.proposer draw) := by
  have hcollect (remaining : List game.Player) (ballot : game.Ballot) :
      deviation.collectVotes history draw offer remaining ballot =
        baseline.collectVotes history draw offer remaining ballot := by
    induction remaining generalizing ballot with
    | nil => rfl
    | cons voter remaining ih => rw [Profile.collectVotes, Profile.collectVotes, ih, hvote]
  have hround : deviation.playRound history draw =
      baseline.votingRound history draw offer (List.finRange game.n) (fun _ => none) := by
    rw [Profile.playRound, hoffer, Profile.votingRound, Profile.votingRound, hcollect]
  have hsupport :
      game.yesVoters
          (baseline.votingRound history draw offer (List.finRange game.n) (fun _ => none)).ballot =
        game.supporters values offer := by
    ext voter
    simp [Game.yesVoters, Game.supporters, hcutoff voter]
  have haccepted :
      game.Passes (baseline.votingRound history draw offer
        (List.finRange game.n) (fun _ => none)).ballot := by
    simpa only [Game.Passes, hsupport] using hpass
  simpa only [hround, Profile.roundValue, Round.payoff, if_pos haccepted] using hbound

/-- At every live history the recognized proposer in a pure public equilibrium cannot
gain by substituting an offer accepted under the given cutoff voting rule. -/
theorem PureProfile.optimalProposalsAt {game : Game} {profile : PureProfile game}
    {values : game.Player → ℝ} (hspe : profile.IsSubgamePerfect)
    (history : History game) (hlive : history.toPublic.IsLive)
    (draw : game.Draw) (offer : game.Offer)
    (hcutoff : ∀ voter,
      (profile.toFull.votingRound history draw offer (List.finRange game.n) (fun _ => none)).ballot
          voter = some (decide (game.delta * values voter ≤ offer.val voter)))
    (hpass : game.quota ≤ (game.supporters values offer).card) :
    offer.val (game.proposer draw) ≤
      profile.toFull.roundValue history (profile.toFull.playRound history draw)
        (game.proposer draw) := by
  let player := game.proposer draw
  let deviation : PureProfile game :=
    ⟨fun history proposer => if proposer = player then offer else profile.offer history proposer,
      profile.vote⟩
  have hdev : deviation.DeviatesOnly profile player :=
    ⟨fun _ _ hne => if_neg hne, fun _ _ _ _ _ _ => rfl⟩
  have hbound := (profile.isSubgamePerfect_iff.mp hspe).afterRecognition player deviation.toFull
    deviation.toFull_isPublic (toFull_deviatesOnly_iff.mpr hdev) history hlive draw
  exact Profile.accepted_deviation_share_le (deviation := deviation.toFull)
    history draw offer hcutoff hpass (by simp [deviation, toFull, player]) rfl hbound

/-- The randomized implementation lets the recognized proposer use a private conditional
draw to select the offer. The proposer observes the draw before acting. Voting and all
subsequent rounds use the public history, and each round has its own fresh draw. -/
structure PrivateOfferProfile (game : Game) where
  offer : PublicHistory game → (proposer : game.Player) →
    game.RecognitionDraw proposer → game.Offer
  vote : PublicHistory game → game.Player → game.Offer → game.Ballot → game.Player → Bool

/-- View a private offer profile on the full representation of the chance moves. -/
def PrivateOfferProfile.toFull {game : Game} (profile : PrivateOfferProfile game) :
    Profile game where
  offer := fun history draw => profile.offer history.toPublic (game.proposer draw) ⟨draw, rfl⟩
  vote := fun history draw => profile.vote history.toPublic (game.proposer draw)

/-- The voting outcome at a public node depends only on the observed offer and prefix. -/
def PrivateOfferProfile.votingRound {game : Game} (profile : PrivateOfferProfile game)
    (history : PublicHistory game) (proposer : game.Player) (offer : game.Offer)
    (remaining : List game.Player) (ballot : game.Ballot) : PublicRound game :=
  ⟨proposer, offer,
    game.collectPublicVotes (profile.vote history proposer offer) remaining ballot⟩

/-- After the private draw the proposer makes an offer, which is then voted on in public. -/
def PrivateOfferProfile.playRound {game : Game} (profile : PrivateOfferProfile game)
    (history : PublicHistory game) (proposer : game.Player) (draw : game.RecognitionDraw proposer) :
    PublicRound game :=
  profile.votingRound history proposer (profile.offer history proposer draw) (List.finRange game.n)
    (fun _ => none)

/-- Projection gives the same outcome of voting for every draw consistent with the proposer. -/
@[simp] theorem PrivateOfferProfile.toFull_votingRound {game : Game}
    (profile : PrivateOfferProfile game) (history : History game) (draw : game.Draw)
    (offer : game.Offer) (remaining : List game.Player) (ballot : game.Ballot) :
    (profile.toFull.votingRound history draw offer remaining ballot).toPublic =
      profile.votingRound history.toPublic (game.proposer draw) offer remaining ballot := by
  exact congrArg (PublicRound.mk (game.proposer draw) offer)
    (profile.toFull.collectVotes_eq_public history draw offer _ rfl remaining ballot)

/-- The random offer and the subsequent public votes agree with the full representation. -/
@[simp] theorem PrivateOfferProfile.toFull_playRound {game : Game}
    (profile : PrivateOfferProfile game) (history : History game) (draw : game.Draw) :
    (profile.toFull.playRound history draw).toPublic =
      profile.playRound history.toPublic (game.proposer draw) ⟨draw, rfl⟩ := by
  unfold Profile.playRound playRound
  rw [toFull_votingRound]
  rfl

/-- The finite-horizon expectation first averages over the public proposer, then over the
private draw conditional on that proposer. -/
def PrivateOfferProfile.truncatedPayoff {game : Game} (profile : PrivateOfferProfile game)
    (player : game.Player) : ℕ → PublicHistory game → ℝ
  | 0, _ => 0
  | horizon + 1, history => game.recognitionAverage fun proposer =>
      game.conditionalAverage proposer fun draw =>
        let round := profile.playRound history proposer draw
        round.payoff player (truncatedPayoff profile player horizon (round :: history))

/-- The value of the privately randomized game is the limit of its truncation payoffs. -/
def PrivateOfferProfile.value {game : Game} (profile : PrivateOfferProfile game)
    (player : game.Player) (history : PublicHistory game) : ℝ :=
  ⨆ horizon : ℕ, profile.truncatedPayoff player horizon history

/-- Evaluate a completed round at its discounted infinite-horizon continuation. -/
def PrivateOfferProfile.roundValue {game : Game} (profile : PrivateOfferProfile game)
    (history : PublicHistory game) (round : PublicRound game) (player : game.Player) : ℝ :=
  round.payoff player (profile.value player (round :: history))

/-- Finite-horizon equality uses conditional chance decomposition at every round. -/
@[simp] theorem PrivateOfferProfile.toFull_truncatedPayoff {game : Game}
    (profile : PrivateOfferProfile game) (player : game.Player) (horizon : ℕ)
    (history : History game) :
    profile.toFull.truncatedPayoff player horizon history =
      profile.truncatedPayoff player horizon history.toPublic := by
  induction horizon generalizing history with
  | zero => rfl
  | succ horizon ih =>
      rw [Profile.truncatedPayoff, truncatedPayoff, game.average_eq_recognition_conditional]
      congr 1
      funext proposer
      congr 1
      funext draw
      obtain ⟨draw, rfl⟩ := draw
      dsimp only
      rw [ih]
      let round := profile.toFull.playRound history draw
      change round.toPublic.payoff player
        (profile.truncatedPayoff player horizon (round.toPublic :: history.toPublic)) = _
      rw [show round.toPublic = _ from profile.toFull_playRound history draw]

/-- Infinite-horizon payoffs agree by equality at every finite horizon. -/
@[simp] theorem PrivateOfferProfile.toFull_value {game : Game} (profile : PrivateOfferProfile game)
    (player : game.Player) (history : History game) :
    profile.toFull.value player history = profile.value player history.toPublic := by
  simp [Profile.value, value]

/-- From a given round, both formulations give the same infinite-horizon payoff. -/
@[simp] theorem PrivateOfferProfile.toFull_roundValue {game : Game}
    (profile : PrivateOfferProfile game) (history : History game) (round : Round game)
    (player : game.Player) :
    profile.toFull.roundValue history round player =
      profile.roundValue history.toPublic round.toPublic player := by
  rw [Profile.roundValue, roundValue, profile.toFull_value]
  rfl

/-- The private draw is local to the proposing player; voting can be changed only at nodes
where the deviating legislator is due to vote. -/
def PrivateOfferProfile.DeviatesOnly {game : Game} (deviation baseline : PrivateOfferProfile game)
    (player : game.Player) : Prop :=
  (∀ history proposer draw, proposer ≠ player →
    deviation.offer history proposer draw = baseline.offer history proposer draw) ∧
  ∀ history proposer offer ballot voter, voter ≠ player →
    deviation.vote history proposer offer ballot voter =
      baseline.vote history proposer offer ballot voter

/-- The lift preserves the unilateral decision rights in the private proposal implementation. -/
theorem PrivateOfferProfile.toFull_deviatesOnly_iff {game : Game}
    {deviation baseline : PrivateOfferProfile game} {player : game.Player} :
    deviation.toFull.DeviatesOnly baseline.toFull player ↔
      deviation.DeviatesOnly baseline player := by
  constructor
  · intro hdev
    constructor
    · intro history proposer draw hne
      obtain ⟨draw, rfl⟩ := draw
      simpa [toFull] using hdev.1 history.toFull draw hne
    · intro history proposer offer ballot voter hne
      simpa [toFull] using hdev.2 history.toFull (game.drawFor proposer) offer ballot voter hne
  · intro hdev
    exact ⟨fun history draw => hdev.1 history.toPublic _ ⟨draw, rfl⟩,
      fun history draw => hdev.2 history.toPublic (game.proposer draw)⟩

/-- The equilibrium inequalities in the private proposal implementation. At the offer stage
the proposer may deviate contingent on the known finite draw. At voting nodes, the offer is
already public, and the continuation payoffs are identical for every hidden draw consistent
with that public node. -/
structure PrivateOfferProfile.IsSubgamePerfect {game : Game} (profile : PrivateOfferProfile game) :
    Prop where
  beforeRecognition : ∀ (player : game.Player) (deviation : PrivateOfferProfile game),
    deviation.DeviatesOnly profile player →
    ∀ history, history.IsLive → deviation.value player history ≤ profile.value player history
  afterPrivateDraw : ∀ (player : game.Player) (deviation : PrivateOfferProfile game),
    deviation.DeviatesOnly profile player →
    ∀ history, history.IsLive →
    ∀ proposer (draw : game.RecognitionDraw proposer),
      deviation.roundValue history (deviation.playRound history proposer draw) player ≤
        profile.roundValue history (profile.playRound history proposer draw) player
  duringVoting : ∀ (player : game.Player) (deviation : PrivateOfferProfile game),
    deviation.DeviatesOnly profile player →
    ∀ history, history.IsLive →
    ∀ proposer offer remaining ballot, game.IsVotingPrefix remaining ballot →
      deviation.roundValue history
        (deviation.votingRound history proposer offer remaining ballot) player ≤
      profile.roundValue history
        (profile.votingRound history proposer offer remaining ballot) player

/-- Optimality conditional on the private draw gives optimality before observing that draw
as well, holding fixed the public recognition of the proposer. -/
theorem PrivateOfferProfile.IsSubgamePerfect.afterRecognition {game : Game}
    {profile deviation : PrivateOfferProfile game} (hspe : profile.IsSubgamePerfect)
    (player : game.Player) (hdev : deviation.DeviatesOnly profile player)
    (history : PublicHistory game) (hlive : history.IsLive) (proposer : game.Player) :
    game.conditionalAverage proposer
        (fun draw =>
          deviation.roundValue history (deviation.playRound history proposer draw) player) ≤
      game.conditionalAverage proposer
        (fun draw =>
          profile.roundValue history (profile.playRound history proposer draw) player) := by
  unfold Game.conditionalAverage
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum fun draw _ =>
    hspe.afterPrivateDraw player deviation hdev history hlive proposer draw

/-- A profile that is stable against full-information deviations at legal subgame roots
also obeys the equilibrium inequalities in the private implementation. -/
theorem PrivateOfferProfile.isSubgamePerfect_of_legal {game : Game}
    {profile : PrivateOfferProfile game} (hspe : profile.toFull.IsLegalSubgamePerfect) :
    profile.IsSubgamePerfect := by
  constructor
  · intro player deviation hdev history hlive
    simpa using hspe.beforeRecognition player deviation.toFull
      (toFull_deviatesOnly_iff.mpr hdev) history.toFull (by simpa using hlive)
  · intro player deviation hdev history hlive proposer draw
    obtain ⟨draw, rfl⟩ := draw
    simpa using hspe.afterRecognition player deviation.toFull
      (toFull_deviatesOnly_iff.mpr hdev) history.toFull (by simpa using hlive) draw
  · intro player deviation hdev history hlive proposer offer remaining ballot hprefix
    simpa using hspe.duringVoting player deviation.toFull
      (toFull_deviatesOnly_iff.mpr hdev) history.toFull (by simpa using hlive)
      (game.drawFor proposer) offer remaining ballot hprefix

/-- Equilibrium on the entire strategy domain also implies equilibrium in the private
offer implementation. -/
theorem PrivateOfferProfile.isSubgamePerfect_of_full {game : Game}
    {profile : PrivateOfferProfile game} (hspe : BaronFerejohn.IsSubgamePerfect profile.toFull) :
    profile.IsSubgamePerfect :=
  isSubgamePerfect_of_legal hspe.isLegal

/-- At every live history and for every private draw the recognized proposer cannot
gain from another proposal accepted under the given cutoff voting rule. -/
theorem PrivateOfferProfile.optimalProposalsAt {game : Game} {profile : PrivateOfferProfile game}
    {values : game.Player → ℝ} (hspe : profile.IsSubgamePerfect)
    (history : History game) (hlive : history.toPublic.IsLive)
    (draw : game.Draw) (offer : game.Offer)
    (hcutoff : ∀ voter,
      (profile.toFull.votingRound history draw offer (List.finRange game.n) (fun _ => none)).ballot
          voter = some (decide (game.delta * values voter ≤ offer.val voter)))
    (hpass : game.quota ≤ (game.supporters values offer).card) :
    offer.val (game.proposer draw) ≤
      profile.toFull.roundValue history (profile.toFull.playRound history draw)
        (game.proposer draw) := by
  let player := game.proposer draw
  let deviation : PrivateOfferProfile game :=
    ⟨fun history proposer draw =>
        if proposer = player then offer else profile.offer history proposer draw, profile.vote⟩
  have hdev : deviation.DeviatesOnly profile player :=
    ⟨fun _ _ _ hne => if_neg hne, fun _ _ _ _ _ _ => rfl⟩
  have hbound :
      deviation.toFull.roundValue history (deviation.toFull.playRound history draw) player ≤
      profile.toFull.roundValue history (profile.toFull.playRound history draw) player := by
    simpa using hspe.afterPrivateDraw player deviation hdev history.toPublic hlive
      player ⟨draw, rfl⟩
  exact Profile.accepted_deviation_share_le (deviation := deviation.toFull)
    history draw offer hcutoff hpass (by simp [deviation, toFull, player]) rfl hbound

/-- The canonical stationary strategy uses the conditional draw for proposing and the
public offer for voting. -/
def Game.privateStationary (game : Game) : PrivateOfferProfile game where
  offer := fun _ _ draw => game.stationary.offer [] draw.val
  vote := fun _ _ offer _ voter => game.thresholdVote offer voter

/-- The conditional lottery implements the stationary profile of the permutation model. -/
@[simp] theorem Game.privateStationary_toFull (game : Game) :
    game.privateStationary.toFull = game.stationary := rfl

/-- The realized invitation set determines the stationary offer. -/
theorem Game.privateStationary_offer_eq (game : Game) (history : PublicHistory game)
    (proposer : game.Player) (draw : game.RecognitionDraw proposer) (voter : game.Player) :
    (game.privateStationary.offer history proposer draw).val voter =
      if voter = proposer then game.proposerShare
      else if voter ∈ game.invitedVoters draw.val then game.votePrice else 0 := by
  obtain ⟨draw, rfl⟩ := draw
  by_cases h : voter = game.proposer draw <;>
    simp [privateStationary, stationary, equilibriumShare, invitedVoters, h]

/-- The privately implemented stationary lottery gives every legislator the fair value. -/
theorem Game.privateStationary_value (game : Game) (player : game.Player)
    (history : PublicHistory game) :
    game.privateStationary.value player history = game.fairValue := by
  have heq := game.privateStationary.toFull_value player history.toFull
  rw [game.privateStationary_toFull, game.stationary_value, PublicHistory.toPublic_toFull] at heq
  exact heq.symm

/-- The stationary lottery yields immediate agreement for all recognition and private draws. -/
theorem Game.privateStationary_passes (game : Game) (history : PublicHistory game)
    (proposer : game.Player) (draw : game.RecognitionDraw proposer) :
    game.Passes (game.privateStationary.playRound history proposer draw).ballot := by
  obtain ⟨draw, rfl⟩ := draw
  have heq := game.privateStationary.toFull_playRound history.toFull draw
  rw [game.privateStationary_toFull, PublicHistory.toPublic_toFull] at heq
  rw [← heq]
  exact game.stationary_passes history.toFull draw

/-- The stationary conditional proposal lottery satisfies the equilibrium inequalities
with public voting and a private draw for proposing. -/
theorem Game.privateStationary_isSubgamePerfect (game : Game) :
    game.privateStationary.IsSubgamePerfect :=
  PrivateOfferProfile.isSubgamePerfect_of_full (game.stationary_isSubgamePerfect)

end

end Bargaining.BaronFerejohn
