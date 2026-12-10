import Bargaining.BaronFerejohn.ConverseBase

/-!
# Necessity in the closed-rule stationary equilibrium

Baron and Ferejohn (1989), Proposition 3 and note 16. A proposer buys a cheapest
minimal winning coalition at reservation prices. Comparing the costs and the
continuation values of legislators with the highest and lowest valuations forces
those values to coincide, even when the allocation of invitations is asymmetric
conditional on the proposer.
-/

namespace Bargaining.BaronFerejohn

open scoped BigOperators

noncomputable section

private theorem positive_size (game : Game) : 0 < (game.n : ℝ) := by
  exact_mod_cast game.n_pos

/-- A draw that recognizes the specified player. -/
private def drawRecognizing (game : Game) (player : game.Player) : game.Draw :=
  Equiv.swap ⟨0, game.n_pos⟩ player

@[simp] private theorem proposer_drawRecognizing (game : Game) (player : game.Player) :
    game.proposer (drawRecognizing game player) = player := by
  simp [Game.proposer, drawRecognizing]

private theorem average_lt_of_pointwise {game : Game} {left right : game.Draw → ℝ}
    (hle : ∀ draw, left draw ≤ right draw) (hstrict : ∃ draw, left draw < right draw) :
    game.average left < game.average right := by
  obtain ⟨draw, hdraw⟩ := hstrict
  have hsum := Finset.sum_lt_sum (s := (Finset.univ : Finset game.Draw))
    (fun draw _ => hle draw) ⟨draw, Finset.mem_univ draw, hdraw⟩
  exact div_lt_div_of_pos_right hsum (by positivity)

/-- A minimal winning coalition consists of the proposer and this many other players. -/
private def Admissible {game : Game} (proposer : game.Player)
    (invited : Finset game.Player) : Prop :=
  proposer ∉ invited ∧ invited.card = game.n / 2

private theorem exists_admissible_without {game : Game} (hsize : 3 ≤ game.n)
    (proposer outsider : game.Player) :
    ∃ invited : Finset game.Player, Admissible proposer invited ∧ outsider ∉ invited := by
  let available := ((Finset.univ : Finset game.Player).erase proposer).erase outsider
  have hlarge : game.n / 2 ≤ available.card := by
    change _ ≤ ((Finset.univ.erase proposer).erase outsider).card
    by_cases h : outsider ∈ Finset.univ.erase proposer
    · rw [Finset.card_erase_of_mem h, Finset.card_erase_of_mem (Finset.mem_univ proposer),
        Finset.card_univ, Fintype.card_fin]
      omega
    · rw [Finset.erase_eq_of_notMem h, Finset.card_erase_of_mem (Finset.mem_univ proposer),
        Finset.card_univ, Fintype.card_fin]
      omega
  obtain ⟨invited, hsubset, hcard⟩ := Finset.exists_subset_card_eq hlarge
  refine ⟨invited, ⟨?_, hcard⟩, ?_⟩
  · intro hp
    exact Finset.notMem_erase proposer _ (Finset.mem_erase.mp (hsubset hp)).2
  · intro ho
    exact Finset.notMem_erase outsider _ (hsubset ho)

/-- The price of acquiring the votes in a candidate coalition. -/
private def cost {game : Game} (prices : game.Player → ℝ)
    (invited : Finset game.Player) : ℝ :=
  ∑ voter ∈ invited, prices voter

private theorem discounted_budget {game : Game} {values : game.Player → ℝ}
    (hnonneg : ∀ player, 0 ≤ values player) (hbudget : ∑ player, values player ≤ 1) :
    ∑ player, game.delta * values player ≤ 1 :=
  (Finset.sum_le_sum fun player _ =>
    mul_le_of_le_one_left (hnonneg player) game.delta_le_one).trans hbudget

private theorem cost_budget {game : Game} {prices : game.Player → ℝ}
    (hnonneg : ∀ player, 0 ≤ prices player) (hbudget : ∑ player, prices player ≤ 1)
    {proposer : game.Player} {invited : Finset game.Player} (hp : proposer ∉ invited) :
    cost prices invited + prices proposer ≤ 1 := by
  rw [add_comm, cost, ← Finset.sum_insert hp]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun voter _ _ => hnonneg voter)).trans hbudget

private theorem profitable_coalition {game : Game} {prices : game.Player → ℝ}
    (hsize : 3 ≤ game.n)
    (hnonneg : ∀ player, 0 ≤ prices player) (hbudget : ∑ player, prices player ≤ 1)
    (proposer : game.Player) (hp : prices proposer < 1) :
    ∃ invited : Finset game.Player, Admissible proposer invited ∧
      prices proposer < 1 - cost prices invited := by
  by_cases hpos : ∃ outsider, outsider ≠ proposer ∧ 0 < prices outsider
  · obtain ⟨outsider, hne, hpositive⟩ := hpos
    obtain ⟨invited, hadm, hout⟩ := exists_admissible_without hsize proposer outsider
    have hnot : outsider ∉ insert proposer invited := by simp [hne, hout]
    have htotal : prices outsider + (prices proposer + cost prices invited) ≤ 1 := by
      unfold cost
      rw [← Finset.sum_insert hadm.1, ← Finset.sum_insert hnot]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun voter _ _ => hnonneg voter)).trans hbudget
    exact ⟨invited, hadm, by linarith⟩
  · obtain ⟨invited, hadm, _⟩ := exists_admissible_without hsize proposer proposer
    have hzero : cost prices invited = 0 := by
      apply Finset.sum_eq_zero
      intro voter hv
      have hne : voter ≠ proposer := by rintro rfl; exact hadm.1 hv
      exact le_antisymm (le_of_not_gt fun h => hpos ⟨voter, hne, h⟩) (hnonneg voter)
    exact ⟨invited, hadm, by simpa [hzero] using hp⟩

/-- The proposer pays reservations in the invited coalition and keeps the residual. -/
private def coalitionShare {game : Game} (prices : game.Player → ℝ)
    (proposer : game.Player) (invited : Finset game.Player) (player : game.Player) : ℝ :=
  (if player = proposer then 1 - cost prices invited else 0) +
    (if player ∈ invited then prices player else 0)

private theorem coalitionShare_eq {game : Game} {prices : game.Player → ℝ}
    {proposer : game.Player} {invited : Finset game.Player} (hp : proposer ∉ invited)
    (player : game.Player) :
    coalitionShare prices proposer invited player =
      if player = proposer then 1 - cost prices invited
      else if player ∈ invited then prices player else 0 := by
  by_cases h : player = proposer
  · subst player
    simp [coalitionShare, hp]
  · simp [coalitionShare, h]

private theorem coalitionShare_sum {game : Game} (prices : game.Player → ℝ)
    (proposer : game.Player) (invited : Finset game.Player) :
    ∑ player, coalitionShare prices proposer invited player = 1 := by
  have hfilter : Finset.univ.filter (· ∈ invited) = invited := by ext; simp
  simp only [coalitionShare, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, ← Finset.sum_filter, hfilter, cost]
  ring

/-- The offer that pays reservation values to this coalition and exhausts the pie. -/
private def offerToCoalition {game : Game} {prices : game.Player → ℝ}
    (hnonneg : ∀ player, 0 ≤ prices player) (hbudget : ∑ player, prices player ≤ 1)
    {proposer : game.Player} {invited : Finset game.Player} (hp : proposer ∉ invited) :
    game.Offer :=
  ⟨coalitionShare prices proposer invited, by
    refine ⟨?_, (coalitionShare_sum prices proposer invited).le⟩
    intro player
    rw [coalitionShare_eq hp]
    split
    · linarith [cost_budget hnonneg hbudget hp, hnonneg proposer]
    · split
      · exact hnonneg player
      · exact le_rfl⟩

/-- A realized proposal is a full allocation to a cheapest minimal winning coalition. -/
private structure CheapestProposal {game : Game} (prices : game.Player → ℝ)
    (proposer : game.Player) (offer : game.Offer) (invited : Finset game.Player) : Prop where
  admissible : Admissible proposer invited
  shares : ∀ player, offer.val player = coalitionShare prices proposer invited player
  cheapest : ∀ alternative, Admissible proposer alternative →
    cost prices invited ≤ cost prices alternative

private theorem coalition_exchange {game : Game} (prices : game.Player → ℝ)
    {invited : Finset game.Player} {leaving joining : game.Player}
    (hleaving : leaving ∈ invited) (hjoining : joining ∉ invited) :
    (insert joining (invited.erase leaving)).card = invited.card ∧
      cost prices (insert joining (invited.erase leaving)) =
        cost prices invited + prices joining - prices leaving := by
  have hnot : joining ∉ invited.erase leaving := fun h => hjoining (Finset.mem_erase.mp h).2
  constructor
  · rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hleaving]
    have := Finset.card_pos.mpr ⟨leaving, hleaving⟩
    omega
  · unfold cost
    rw [Finset.sum_insert hnot]
    linarith [Finset.sum_erase_add invited prices hleaving]

/-- A strictly cheaper voter who is available is invited whenever a dearer voter is. -/
private theorem CheapestProposal.included_of_cheaper {game : Game}
    {prices : game.Player → ℝ} {proposer : game.Player} {offer : game.Offer}
    {invited : Finset game.Player} (hform : CheapestProposal prices proposer offer invited)
    {lower higher : game.Player} (havailable : lower ≠ proposer) (hhigher : higher ∈ invited)
    (hprice : prices lower < prices higher) : lower ∈ invited := by
  by_contra hlower
  obtain ⟨hcard, hcost⟩ := coalition_exchange prices hhigher hlower
  have hadm : Admissible proposer (insert lower (invited.erase higher)) := by
    refine ⟨?_, hcard.trans hform.admissible.2⟩
    simp [Ne.symm havailable, hform.admissible.1]
  linarith [hform.cheapest _ hadm]

/-- The higher-priced proposer can save at most the price gap on a coalition. -/
private theorem CheapestProposal.retainer_gap {game : Game} {prices : game.Player → ℝ}
    {lower higher : game.Player} {lowerOffer higherOffer : game.Offer}
    {lowerInvited higherInvited : Finset game.Player}
    (hlo : CheapestProposal prices lower lowerOffer lowerInvited)
    (hhi : CheapestProposal prices higher higherOffer higherInvited)
    (hne : lower ≠ higher) (hprice : prices lower ≤ prices higher) :
    (1 - cost prices higherInvited) - (1 - cost prices lowerInvited) ≤
      prices higher - prices lower := by
  by_cases hloInvited : lower ∈ higherInvited
  · obtain ⟨hcard, hcost⟩ := coalition_exchange prices hloInvited hhi.admissible.1
    have hadm : Admissible lower (insert higher (higherInvited.erase lower)) := by
      refine ⟨?_, hcard.trans hhi.admissible.2⟩
      simp [hne]
    linarith [hlo.cheapest _ hadm]
  · linarith [hlo.cheapest higherInvited ⟨hloInvited, hhi.admissible.2⟩]

private theorem average_add_scaled (game : Game) (left right : game.Draw → ℝ)
    (a b : ℝ) :
    game.average (fun draw => a * left draw + b * right draw) =
      a * game.average left + b * game.average right := by
  unfold Game.average
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, add_div,
    mul_div_assoc, mul_div_assoc]

/-- Average a proposer payoff and an outside payoff that is constant across other draws. -/
private theorem average_recognized (game : Game) (player : game.Player) (own outside : ℝ) :
    game.average (fun draw => if game.proposer draw = player then own else outside) =
      (own + ((game.n : ℝ) - 1) * outside) / (game.n : ℝ) := by
  have heq :
      (fun draw => if game.proposer draw = player then own else outside) =
        (fun draw => (own - outside) * (if game.proposer draw = player then 1 else 0) +
          outside * 1) := by
    funext draw
    split <;> simp_all
  rw [heq, average_add_scaled, game.uniform_recognition, game.average_const, Game.fairValue]
  field_simp [ne_of_gt (positive_size game)]
  ring

/-- A cheapest coalition has the same cost at every draw that recognizes its proposer. -/
private theorem retained_eq {game : Game} {prices : game.Player → ℝ}
    {offers : game.Draw → game.Offer} {invited : game.Draw → Finset game.Player}
    (hform : ∀ draw, CheapestProposal prices (game.proposer draw) (offers draw) (invited draw))
    (first second : game.Draw) (hsame : game.proposer first = game.proposer second) :
    cost prices (invited first) = cost prices (invited second) := by
  apply le_antisymm
  · exact (hform first).cheapest _ (hsame ▸ (hform second).admissible)
  · exact (hform second).cheapest _ (hsame.symm ▸ (hform first).admissible)

/-- Under positive discounting, an invitation to a highest-valued voter means that each
strictly cheaper voter is invited in every draw in which someone else proposes. -/
private theorem all_cheaper_invited {game : Game} {values : game.Player → ℝ}
    {offers : game.Draw → game.Offer} {invited : game.Draw → Finset game.Player}
    (hdelta : 0 < game.delta)
    (hform : ∀ draw, CheapestProposal (fun player => game.delta * values player)
      (game.proposer draw) (offers draw) (invited draw))
    (upper : ℝ) (hmaxBought : ∃ draw top, top ∈ invited draw ∧ values top = upper) :
    ∀ draw lower, lower ≠ game.proposer draw → values lower < upper →
      lower ∈ invited draw := by
  let below : Finset game.Player := Finset.univ.filter (fun player => values player < upper)
  have hbelow (player : game.Player) : player ∈ below ↔ values player < upper := by
    simp [below]
  have hcard : below.card ≤ game.n / 2 := by
    obtain ⟨draw, top, htop, hvtop⟩ := hmaxBought
    have hs : below ⊆ insert (game.proposer draw) ((invited draw).erase top) := by
      intro player hplayer
      by_cases hself : player = game.proposer draw
      · simp [hself]
      · have hlt : values player < values top := hvtop ▸ (hbelow player).mp hplayer
        have hinv := (hform draw).included_of_cheaper hself htop
          (mul_lt_mul_of_pos_left hlt hdelta)
        have hne : player ≠ top := fun heq => (ne_of_lt hlt) (congrArg values heq)
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hinv⟩)
    have hsize := Finset.card_le_card hs
    have hnot : game.proposer draw ∉ (invited draw).erase top :=
      fun h => (hform draw).admissible.1 (Finset.mem_erase.mp h).2
    have hpos := Finset.card_pos.mpr ⟨top, htop⟩
    rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem htop] at hsize
    have hadm := (hform draw).admissible.2
    omega
  intro draw lower hself hlower
  by_contra hnot
  have hs : invited draw ⊆ below.erase (game.proposer draw) := by
    intro player hinv
    have hnotSelf : player ≠ game.proposer draw := by
      rintro rfl
      exact (hform draw).admissible.1 hinv
    refine Finset.mem_erase.mpr ⟨hnotSelf, (hbelow player).mpr ?_⟩
    by_contra! hupper
    exact hnot ((hform draw).included_of_cheaper hself hinv
      (mul_lt_mul_of_pos_left (hlower.trans_le hupper) hdelta))
  have heligible := Finset.eq_of_subset_of_card_le hs (by
    rw [(hform draw).admissible.2]
    exact Finset.card_erase_le.trans hcard)
  exact hnot (heligible ▸ Finset.mem_erase.mpr ⟨hself, (hbelow lower).mpr hlower⟩)

/-- Uniform recognition and optimal coalition prices force equal continuation values. -/
private theorem fair_values_of_cheapest {game : Game} {values : game.Player → ℝ}
    {offers : game.Draw → game.Offer} {invited : game.Draw → Finset game.Player}
    (hsize : 3 ≤ game.n)
    (hpositive : ∀ player, 0 < values player)
    (hform : ∀ draw, CheapestProposal (fun player => game.delta * values player)
      (game.proposer draw) (offers draw) (invited draw))
    (hbellman : ∀ player, values player = game.average (fun draw => (offers draw).val player)) :
    ∀ player, values player = game.fairValue := by
  let prices := fun player => game.delta * values player
  let retained := fun player => 1 - cost prices (invited (drawRecognizing game player))
  have hshare (draw : game.Draw) (player : game.Player) :
      (offers draw).val player =
        if game.proposer draw = player then retained player
        else if player ∈ invited draw then prices player else 0 := by
    rw [(hform draw).shares, coalitionShare_eq (hform draw).admissible.1]
    by_cases hself : game.proposer draw = player
    · have hcost := retained_eq hform draw (drawRecognizing game player) (by simpa using hself)
      simp [hself, retained, prices, hcost]
    · simp [hself, Ne.symm hself, prices]
  by_cases hdelta : 0 < game.delta
  swap
  · have hzero : game.delta = 0 := le_antisymm (le_of_not_gt hdelta) game.delta_nonneg
    have hprices : ∀ player, prices player = 0 := by simp [prices, hzero]
    have hret : ∀ player, retained player = 1 := by simp [retained, cost, hprices]
    intro player
    rw [hbellman]
    simpa only [hshare, hprices, hret, ite_self] using game.uniform_recognition player
  have hcost_nonneg (player : game.Player) : 0 ≤ prices player :=
    mul_nonneg game.delta_nonneg (hpositive player).le
  have hpay_floor (player : game.Player) (draw : game.Draw) :
      (if game.proposer draw = player then retained player else 0) ≤
        (offers draw).val player := by
    by_cases hself : game.proposer draw = player
    · simp [hshare, hself]
    · simpa [hself] using (offers draw).property.1 player
  have hpay_ceiling (player : game.Player) (draw : game.Draw) :
      (offers draw).val player ≤
        if game.proposer draw = player then retained player else prices player := by
    by_cases hself : game.proposer draw = player
    · simp [hshare, hself]
    · simp only [hshare, if_neg hself]
      split
      · rfl
      · exact hcost_nonneg player
  have hret_gap (lower higher : game.Player) (hne : lower ≠ higher)
      (hprices : prices lower ≤ prices higher) :
      retained higher - retained lower ≤ prices higher - prices lower := by
    have hlo : CheapestProposal prices lower (offers (drawRecognizing game lower))
        (invited (drawRecognizing game lower)) := by
      simpa only [proposer_drawRecognizing] using hform (drawRecognizing game lower)
    have hhi : CheapestProposal prices higher (offers (drawRecognizing game higher))
        (invited (drawRecognizing game higher)) := by
      simpa only [proposer_drawRecognizing] using hform (drawRecognizing game higher)
    exact hlo.retainer_gap hhi hne hprices
  have hprice_gap (lower higher : game.Player) (hgap : values lower ≤ values higher) :
      prices higher - prices lower ≤ values higher - values lower := by
    change game.delta * values higher - game.delta * values lower ≤ _
    rw [← mul_sub]
    exact mul_le_of_le_one_left (sub_nonneg.mpr hgap) game.delta_le_one
  have huniv : (Finset.univ : Finset game.Player).Nonempty :=
    ⟨⟨0, game.n_pos⟩, Finset.mem_univ _⟩
  obtain ⟨least, _, hleast⟩ := Finset.exists_min_image Finset.univ values huniv
  obtain ⟨greatest, _, hgreatest⟩ := Finset.exists_max_image Finset.univ values huniv
  have hextrema : values greatest ≤ values least := by
    by_contra! hlt
    have hgap_pos := sub_pos.mpr hlt
    have hn := positive_size game
    by_cases hmaxBought : ∃ draw top, top ∈ invited draw ∧ values top = values greatest
    · -- A cheapest voter is invited whenever someone else proposes.
      -- At least one highest-valued voter is excluded when the cheapest voter proposes.
      have hcheaper := all_cheaper_invited hdelta hform (values greatest) hmaxBought
      let draw := drawRecognizing game least
      have hproposer : game.proposer draw = least := by simp [draw]
      have hroom : (invited draw).card < (Finset.univ.erase least).card := by
        rw [(hform draw).admissible.2, Finset.card_erase_of_mem (Finset.mem_univ least),
          Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨missed, hother_mem, hmissed⟩ := Finset.exists_mem_notMem_of_card_lt_card hroom
      have hother := (Finset.mem_erase.mp hother_mem).1
      have hv_missed : values missed = values greatest := by
        apply le_antisymm (hgreatest missed (Finset.mem_univ missed))
        exact le_of_not_gt fun h =>
          hmissed (hcheaper draw missed (by simpa [hproposer] using hother) h)
      have hmissed_strict :
          (offers draw).val missed <
            if game.proposer draw = missed then retained missed else prices missed := by
        have hnotSelf : game.proposer draw ≠ missed := by simpa [hproposer] using hother.symm
        simpa [hshare, hnotSelf, hmissed] using mul_pos hdelta (hpositive missed)
      have hhigh_avg : values missed <
          (retained missed + ((game.n : ℝ) - 1) * prices missed) / (game.n : ℝ) := by
        rw [hbellman missed, ← average_recognized]
        exact average_lt_of_pointwise (hpay_ceiling missed) ⟨draw, hmissed_strict⟩
      have hlow_eq (otherDraw : game.Draw) :
          (offers otherDraw).val least =
            if game.proposer otherDraw = least then retained least else prices least := by
        rw [hshare]
        by_cases hself : game.proposer otherDraw = least
        · simp [hself]
        · simp [hself, hcheaper otherDraw least (Ne.symm hself) hlt]
      have hlow_avg : values least =
          (retained least + ((game.n : ℝ) - 1) * prices least) / (game.n : ℝ) := by
        rw [hbellman least]
        simp only [hlow_eq, average_recognized]
      have hhigh := (lt_div_iff₀ hn).mp hhigh_avg
      have hlow := (eq_div_iff (ne_of_gt hn)).mp hlow_avg
      have hgap : values least ≤ values missed := by rw [hv_missed]; exact hlt.le
      have hret := hret_gap least missed hother.symm
        (mul_le_mul_of_nonneg_left hgap game.delta_nonneg)
      have hcontrast : (values missed - values least) * (game.n : ℝ) <
          (prices missed - prices least) * (game.n : ℝ) := by
        nlinarith only [hhigh, hlow, hret]
      have hprice_le := mul_le_mul_of_nonneg_right (hprice_gap least missed hgap) hn.le
      exact (not_lt_of_ge hprice_le) hcontrast
    · -- A highest-valued voter earns only the proposer payoff if never invited.
      have hhi_eq (draw : game.Draw) :
          (offers draw).val greatest =
            if game.proposer draw = greatest then retained greatest else 0 := by
        have hmissed : greatest ∉ invited draw := fun h => hmaxBought ⟨draw, greatest, h, rfl⟩
        simp [hshare, hmissed]
      have hhigh_avg : values greatest = retained greatest / (game.n : ℝ) := by
        rw [hbellman greatest]
        simp only [hhi_eq, average_recognized, mul_zero, add_zero]
      have hlow_avg : retained least / (game.n : ℝ) ≤ values least := by
        rw [hbellman least]
        have h := game.average_mono (hpay_floor least)
        simpa only [average_recognized, mul_zero, add_zero] using h
      have hhigh := (eq_div_iff (ne_of_gt hn)).mp hhigh_avg
      have hlow := (div_le_iff₀ hn).mp hlow_avg
      have hne : least ≠ greatest := fun heq => (ne_of_lt hlt) (congrArg values heq)
      have hret := hret_gap least greatest hne (mul_le_mul_of_nonneg_left hlt.le game.delta_nonneg)
      have hprices := hprice_gap least greatest hlt.le
      have hsize_real : (1 : ℝ) < game.n := by exact_mod_cast (show 1 < game.n by omega)
      nlinarith only [hhigh, hlow, hret, hprices, mul_pos hgap_pos (sub_pos.mpr hsize_real)]
  have hsum : ∑ player, values player = 1 := by
    simp only [hbellman, game.sum_average]
    have htotal (draw : game.Draw) : ∑ player, (offers draw).val player = 1 := by
      simp only [(hform draw).shares, coalitionShare_sum]
    simp [htotal]
  have heq (player : game.Player) : values player = values least :=
    le_antisymm ((hgreatest player (Finset.mem_univ player)).trans hextrema)
      (hleast player (Finset.mem_univ player))
  have hscale : (game.n : ℝ) * values least = 1 := by
    calc
      _ = ∑ _ : game.Player, values least := by simp
      _ = ∑ player, values player := Finset.sum_congr rfl fun player _ => (heq player).symm
      _ = 1 := hsum
  intro player
  rw [heq player, Game.fairValue]
  exact (eq_div_iff (ne_of_gt (positive_size game))).mpr (by rwa [mul_comm])

/-- Buying the invited votes and retaining the residual meets the majority quota,
including the proposer's own vote. -/
private theorem quota_offerToCoalition {game : Game} {values : game.Player → ℝ}
    (hnonneg : ∀ player, 0 ≤ game.delta * values player)
    (hbudget : ∑ player, game.delta * values player ≤ 1)
    {proposer : game.Player} {invited : Finset game.Player} (hadm : Admissible proposer invited) :
    game.quota ≤ (game.supporters values (offerToCoalition hnonneg hbudget hadm.1)).card := by
  have hs : insert proposer invited ⊆
      game.supporters values (offerToCoalition hnonneg hbudget hadm.1) := by
    intro player hmem
    have hprice : game.delta * values player ≤
        coalitionShare (fun other => game.delta * values other) proposer invited player := by
      rw [coalitionShare_eq hadm.1]
      by_cases hself : player = proposer
      · subst player
        simp only [if_true]
        linarith [cost_budget hnonneg hbudget hadm.1]
      · have hinvited := (Finset.mem_insert.mp hmem).resolve_left hself
        simp [hself, hinvited]
    simpa [Game.supporters, offerToCoalition] using hprice
  simpa only [Game.quota, Finset.card_insert_of_notMem hadm.1, hadm.2] using
    Finset.card_le_card hs

/-- Every affordable minimal coalition gives a lower bound on the proposer's equilibrium
payoff after recognition. -/
private theorem proposer_can_keep {game : Game} {profile : Profile game}
    {values : game.Player → ℝ}
    (hnonneg : ∀ player, 0 ≤ game.delta * values player)
    (hbudget : ∑ player, game.delta * values player ≤ 1)
    (history : History game) (draw : game.Draw)
    (hopt : ∀ offer, game.quota ≤ (game.supporters values offer).card →
      offer.val (game.proposer draw) ≤
        profile.roundValue history (profile.playRound history draw) (game.proposer draw))
    {invited : Finset game.Player}
    (hadm : Admissible (game.proposer draw) invited) :
    1 - cost (fun player => game.delta * values player) invited ≤
      profile.roundValue history (profile.playRound history draw) (game.proposer draw) := by
  have h := hopt (offerToCoalition hnonneg hbudget hadm.1)
    (quota_offerToCoalition hnonneg hbudget hadm)
  change coalitionShare _ _ _ _ ≤ _ at h
  simpa only [coalitionShare_eq hadm.1, if_true] using h

private theorem stationary_values_positive {game : Game} {profile : Profile game}
    {values : game.Player → ℝ} (hsize : 3 ≤ game.n)
    (hstationary : ∀ player, profile.value player [] = values player)
    (hopt : ∀ draw offer, game.quota ≤ (game.supporters values offer).card →
      offer.val (game.proposer draw) ≤
        profile.roundValue [] (profile.playRound [] draw) (game.proposer draw))
    (hnonneg : ∀ player, 0 ≤ game.delta * values player)
    (hbudget : ∑ player, game.delta * values player ≤ 1) (player : game.Player) :
    0 < values player := by
  by_contra! hzero
  have hval : values player = 0 :=
    le_antisymm hzero (by simpa only [hstationary player] using profile.value_nonneg player [])
  obtain ⟨invited, hadm, hgain⟩ :=
    profitable_coalition hsize hnonneg hbudget player (by simp [hval])
  let draw := drawRecognizing game player
  have hadm_draw : Admissible (game.proposer draw) invited := by simpa [draw] using hadm
  have hkeep := proposer_can_keep hnonneg hbudget [] draw (hopt draw) hadm_draw
  have hstrict : 0 < profile.roundValue [] (profile.playRound [] draw) player := by
    have hpos : 0 < 1 - cost (fun voter => game.delta * values voter) invited := by
      simpa [hval] using hgain
    simpa [draw] using hpos.trans_le hkeep
  have hother (d : game.Draw) : 0 ≤ profile.roundValue [] (profile.playRound [] d) player := by
    unfold Profile.roundValue Round.payoff
    split
    · exact (profile.playRound [] d).offer.property.1 player
    · exact mul_nonneg game.delta_nonneg (profile.value_nonneg _ _)
  have havg := average_lt_of_pointwise hother ⟨draw, hstrict⟩
  rw [game.average_const, ← profile.value_eq_average_roundValue, hstationary, hval] at havg
  exact (lt_irrefl _ havg)

private theorem round_value_of_pass {game : Game} {profile : Profile game}
    {history : History game} {draw : game.Draw}
    (hpass : game.Passes (profile.playRound history draw).ballot) (player : game.Player) :
    profile.roundValue history (profile.playRound history draw) player =
      (profile.offer history draw).val player := if_pos hpass

/-- At a fixed draw with cutoff voting, the set of supporters determines adoption. -/
private theorem passes_at_cutoff {game : Game} {profile : Profile game}
    {values : game.Player → ℝ} (history : History game) (draw : game.Draw)
    (hcutoff : ∀ player, (profile.playRound history draw).ballot player =
      some (decide (game.delta * values player ≤ (profile.offer history draw).val player))) :
    game.Passes (profile.playRound history draw).ballot ↔
      game.quota ≤ (game.supporters values (profile.offer history draw)).card := by
  have hs : game.yesVoters (profile.playRound history draw).ballot =
      game.supporters values (profile.offer history draw) := by
    ext player
    simp [Game.yesVoters, Game.supporters, hcutoff]
  rw [Game.Passes, hs]

/-- Optimality exhausts the pie and binds the price for every invited voter. -/
private theorem cheapest_proposal {game : Game} {profile : Profile game}
    {values : game.Player → ℝ}
    (hnonneg : ∀ player, 0 ≤ game.delta * values player)
    (hbudget : ∑ player, game.delta * values player ≤ 1)
    (history : History game) (draw : game.Draw)
    (hopt : ∀ offer, game.quota ≤ (game.supporters values offer).card →
      offer.val (game.proposer draw) ≤
        profile.roundValue history (profile.playRound history draw) (game.proposer draw))
    (hquota : game.quota ≤ (game.supporters values (profile.offer history draw)).card)
    (hpass : game.Passes (profile.playRound history draw).ballot) :
    ∃ invited, CheapestProposal (fun player => game.delta * values player)
      (game.proposer draw) (profile.offer history draw) invited := by
  let proposer := game.proposer draw
  let prices := fun player => game.delta * values player
  let offer := profile.offer history draw
  let supporters := game.supporters values offer
  change game.quota ≤ supporters.card at hquota
  have hcount : game.n / 2 ≤ (supporters.erase proposer).card := by
    unfold Game.quota at hquota
    by_cases hself : proposer ∈ supporters
    · rw [Finset.card_erase_of_mem hself]
      omega
    · rw [Finset.erase_eq_of_notMem hself]
      omega
  obtain ⟨invited, hsubset, hcard⟩ := Finset.exists_subset_card_eq hcount
  have hadm : Admissible proposer invited :=
    ⟨fun h => Finset.notMem_erase proposer supporters (hsubset h), hcard⟩
  have hkeep (alternative : Finset game.Player) (halt : Admissible proposer alternative) :
      1 - cost prices alternative ≤ offer.val proposer := by
    rw [← round_value_of_pass hpass proposer]
    exact proposer_can_keep hnonneg hbudget history draw hopt halt
  have hle (player : game.Player) :
      coalitionShare prices proposer invited player ≤ offer.val player := by
    rw [coalitionShare_eq hadm.1]
    by_cases hself : player = proposer
    · subst player
      simpa only [if_true] using hkeep invited hadm
    · by_cases hinvited : player ∈ invited
      · have hs : player ∈ supporters := (Finset.mem_erase.mp (hsubset hinvited)).2
        have hpay : prices player ≤ offer.val player := (Finset.mem_filter.mp hs).2
        simpa only [if_neg hself, if_pos hinvited] using hpay
      · simpa only [if_neg hself, if_neg hinvited] using offer.property.1 player
  have hsame (player : game.Player) :
      offer.val player = coalitionShare prices proposer invited player := by
    have heq : (∑ player, coalitionShare prices proposer invited player) =
        ∑ player, offer.val player := by
      apply le_antisymm (Finset.sum_le_sum fun player _ => hle player)
      rw [coalitionShare_sum]
      exact offer.property.2
    exact ((Finset.sum_eq_sum_iff_of_le (fun player _ => hle player)).mp heq player
      (Finset.mem_univ player)).symm
  refine ⟨invited, ⟨hadm, hsame, ?_⟩⟩
  intro alternative halt
  have haltkeep := hkeep alternative halt
  rw [hsame proposer, coalitionShare_eq hadm.1, if_pos rfl] at haltkeep
  linarith

/-- The necessary outcomes of the stationary refined closed-rule equilibrium.
Invitation frequencies are identified when the price of an invitation is positive.
The allocations can come from deterministic cycles or lotteries. -/
structure RefinedOutcome {game : Game} (profile : Profile game) (values : game.Player → ℝ) :
    Prop where
  values_eq_fair : ∀ player, values player = game.fairValue
  passes : ∀ history draw, game.Passes (profile.playRound history draw).ballot
  cutoff_at_fair : profile.CutoffVoting (fun _ => game.fairValue)
  allocation : ∀ history, ∃ invited : game.Draw → Finset game.Player,
    (∀ draw, game.proposer draw ∉ invited draw ∧ (invited draw).card = game.n / 2 ∧
      ∀ player, (profile.offer history draw).val player =
        if player = game.proposer draw then game.proposerShare
        else if player ∈ invited draw then game.votePrice else 0) ∧
    (0 < game.delta → ∀ player,
      game.average (fun draw => if player ∈ invited draw then 1 else 0) =
        ((game.n / 2 : ℕ) : ℝ) / (game.n : ℝ))

/-- The necessary outcomes at histories where the game can continue. -/
structure LiveRefinedOutcome {game : Game} (profile : Profile game) (values : game.Player → ℝ)
    (live : History game → Prop) : Prop where
  values_eq_fair : ∀ player, values player = game.fairValue
  passes : ∀ history, live history → ∀ draw, game.Passes (profile.playRound history draw).ballot
  cutoff_at_fair : ∀ history, live history → ∀ draw offer player,
    (profile.votingRound history draw offer (List.finRange game.n) (fun _ => none)).ballot player =
      some (decide (game.delta * game.fairValue ≤ offer.val player))
  allocation : ∀ history, live history → ∃ invited : game.Draw → Finset game.Player,
    (∀ draw, game.proposer draw ∉ invited draw ∧ (invited draw).card = game.n / 2 ∧
      ∀ player, (profile.offer history draw).val player =
        if player = game.proposer draw then game.proposerShare
        else if player ∈ invited draw then game.votePrice else 0) ∧
    (0 < game.delta → ∀ player,
      game.average (fun draw => if player ∈ invited draw then 1 else 0) =
        ((game.n / 2 : ℕ) : ℝ) / (game.n : ℝ))

/-- For at least three legislators, the payoff recursion and proposer optimality force
immediate agreement and the fair allocation on the live game tree. -/
theorem stationary_necessity_on_live {game : Game} (profile : Profile game)
    (values : game.Player → ℝ) (hsize : 3 ≤ game.n) (live : History game → Prop)
    (hzero : live [])
    (hnext : ∀ history, live history → ∀ draw,
      ¬ game.Passes (profile.playRound history draw).ballot →
        live (profile.playRound history draw :: history))
    (hstationary : ∀ player history,
      live history → profile.value player history = values player)
    (hcutoff : ∀ history, live history → ∀ draw offer player,
      (profile.votingRound history draw offer (List.finRange game.n) (fun _ => none)).ballot
        player = some (decide (game.delta * values player ≤ offer.val player)))
    (hopt : ∀ history, live history → ∀ draw offer,
      game.quota ≤ (game.supporters values offer).card →
        offer.val (game.proposer draw) ≤
          profile.roundValue history (profile.playRound history draw) (game.proposer draw)) :
    LiveRefinedOutcome profile values live := by
  have hvalues_nonneg (player : game.Player) : 0 ≤ values player := by
    simpa only [hstationary player [] hzero] using profile.value_nonneg player []
  have hvalues_budget : ∑ player, values player ≤ 1 := by
    simpa only [hstationary _ [] hzero] using profile.sum_value_le_one []
  have hprice_nonneg (player : game.Player) : 0 ≤ game.delta * values player :=
    mul_nonneg game.delta_nonneg (hvalues_nonneg player)
  have hprice_budget : ∑ player, game.delta * values player ≤ 1 :=
    discounted_budget hvalues_nonneg hvalues_budget
  have hpositive := stationary_values_positive hsize (fun player => hstationary player [] hzero)
    (hopt [] hzero) hprice_nonneg hprice_budget
  have hpass (history : History game) (hlive : live history) (draw : game.Draw) :
      game.Passes (profile.playRound history draw).ballot := by
    let proposer := game.proposer draw
    have hrest : 0 < ∑ player ∈ Finset.univ.erase proposer, values player := by
      apply Finset.sum_pos (fun player _ => hpositive player)
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ proposer),
        Finset.card_univ, Fintype.card_fin]
      omega
    have hp : game.delta * values proposer < 1 := calc
      _ ≤ values proposer := mul_le_of_le_one_left (hvalues_nonneg proposer) game.delta_le_one
      _ < 1 := by
        linarith [Finset.sum_erase_add Finset.univ values (Finset.mem_univ proposer)]
    obtain ⟨invited, hadm, hgain⟩ :=
      profitable_coalition hsize hprice_nonneg hprice_budget proposer hp
    have hstrict := hgain.trans_le (proposer_can_keep hprice_nonneg hprice_budget history draw
      (hopt history hlive draw) hadm)
    by_contra hrejected
    rw [Profile.roundValue, Round.payoff, if_neg hrejected,
      hstationary _ _ (hnext history hlive draw hrejected)] at hstrict
    exact lt_irrefl _ hstrict
  have hbellman (history : History game) (hlive : live history) (player : game.Player) :
      values player = game.average (fun draw => (profile.offer history draw).val player) := by
    rw [← hstationary player history hlive, profile.value_eq_average_roundValue]
    simp only [funext fun draw => round_value_of_pass (hpass history hlive draw) player]
  have hcheapest (history : History game) (hlive : live history) (draw : game.Draw) :
      ∃ invited, CheapestProposal (fun player => game.delta * values player)
        (game.proposer draw) (profile.offer history draw) invited := by
    have hquota := (passes_at_cutoff history draw
      (hcutoff history hlive draw (profile.offer history draw))).mp (hpass history hlive draw)
    exact cheapest_proposal hprice_nonneg hprice_budget history draw (hopt history hlive draw)
      hquota (hpass history hlive draw)
  choose invited hinvited using hcheapest
  have hfair := fair_values_of_cheapest hsize hpositive (hinvited [] hzero) (hbellman [] hzero)
  have hprice (player : game.Player) : game.delta * values player = game.votePrice := by
    rw [hfair, Game.fairValue, Game.votePrice, mul_one_div]
  refine ⟨hfair, hpass, ?_, ?_⟩
  · intro history hlive draw offer player
    simpa only [hfair] using hcutoff history hlive draw offer player
  intro history hlive
  have hshares (draw : game.Draw) (player : game.Player) :
      (profile.offer history draw).val player =
        if player = game.proposer draw then game.proposerShare
        else if player ∈ invited history hlive draw then game.votePrice else 0 := by
    have hform := hinvited history hlive draw
    have hcost : cost (fun player => game.delta * values player) (invited history hlive draw) =
        ((game.n / 2 : ℕ) : ℝ) * game.votePrice := by
      simp [cost, hprice, hform.admissible.2]
    rw [hform.shares, coalitionShare_eq hform.admissible.1, hcost]
    simp only [hprice, Game.proposerShare]
  refine ⟨invited history hlive, fun draw => ⟨(hinvited history hlive draw).admissible.1,
    (hinvited history hlive draw).admissible.2, hshares draw⟩, ?_⟩
  intro hdelta player
  have hdecomp (draw : game.Draw) : (profile.offer history draw).val player =
      game.proposerShare * (if game.proposer draw = player then 1 else 0) +
      game.votePrice * (if player ∈ invited history hlive draw then 1 else 0) := by
    rw [hshares]
    by_cases hself : player = game.proposer draw
    · subst player
      simp [(hinvited history hlive draw).admissible.1]
    · simp only [if_neg hself, if_neg (Ne.symm hself), mul_zero, zero_add]
      split <;> simp_all
  have hmoment := hbellman history hlive player
  rw [hfair, funext hdecomp, average_add_scaled, game.uniform_recognition,
    Game.proposerShare] at hmoment
  have hm : ((game.n / 2 : ℕ) : ℝ) * game.fairValue =
      ((game.n / 2 : ℕ) : ℝ) / (game.n : ℝ) := by rw [Game.fairValue, mul_one_div]
  rw [← hm]
  have hprice_pos : 0 < game.votePrice := div_pos hdelta (positive_size game)
  apply mul_left_cancel₀ (ne_of_gt hprice_pos)
  nlinarith only [hmoment]

/-- A lone legislator can secure the whole pie. At unit discount, requiring the
same offer in equivalent live subgames excludes costless finite postponement. -/
theorem singleton_stationary_necessity_on_live {game : Game} (profile : Profile game)
    (values : game.Player → ℝ) (hsize : game.n = 1) (live : History game → Prop)
    (hzero : live [])
    (hnext : ∀ history, live history → ∀ draw,
      ¬ game.Passes (profile.playRound history draw).ballot →
        live (profile.playRound history draw :: history))
    (hstationary : ∀ player history,
      live history → profile.value player history = values player)
    (hcutoff : ∀ history, live history → ∀ draw offer player,
      (profile.votingRound history draw offer (List.finRange game.n) (fun _ => none)).ballot
        player = some (decide (game.delta * values player ≤ offer.val player)))
    (hopt : ∀ history, live history → ∀ draw offer,
      game.quota ≤ (game.supporters values offer).card →
        offer.val (game.proposer draw) ≤
          profile.roundValue history (profile.playRound history draw) (game.proposer draw))
    (hstationaryOffers : game.delta = 1 → ∀ history, live history → ∀ draw,
      profile.offer history draw = profile.offer [] draw) :
    LiveRefinedOutcome profile values live := by
  letI : Subsingleton game.Player := ⟨fun first second => Fin.ext (by
    have := first.isLt
    have := second.isLt
    omega)⟩
  letI : Subsingleton game.Draw := ⟨fun first second =>
    Equiv.ext fun _ => Subsingleton.elim _ _⟩
  have hvalues_nonneg (player : game.Player) : 0 ≤ values player := by
    simpa only [hstationary player [] hzero] using profile.value_nonneg player []
  have hvalues_budget : ∑ player, values player ≤ 1 := by
    simpa only [hstationary _ [] hzero] using profile.sum_value_le_one []
  have hprice_nonneg (player : game.Player) : 0 ≤ game.delta * values player :=
    mul_nonneg game.delta_nonneg (hvalues_nonneg player)
  have hprice_budget := discounted_budget hvalues_nonneg hvalues_budget
  have hround (history : History game) (hlive : live history) (draw : game.Draw)
      (player : game.Player) :
      profile.roundValue history (profile.playRound history draw) player = 1 := by
    have hadm : Admissible (game.proposer draw) (∅ : Finset game.Player) :=
      ⟨Finset.notMem_empty _, by simp [hsize]⟩
    have hkeep := proposer_can_keep hprice_nonneg hprice_budget history draw
      (hopt history hlive draw) hadm
    have hself : game.proposer draw = player := Subsingleton.elim _ _
    rw [hself] at hkeep
    refine le_antisymm ?_ (by simpa [cost] using hkeep)
    by_cases hpass : game.Passes (profile.playRound history draw).ballot
    · rw [round_value_of_pass hpass]
      exact (profile.offer history draw).share_le_one player
    · rw [Profile.roundValue, Round.payoff, if_neg hpass,
        hstationary _ _ (hnext history hlive draw hpass)]
      refine (mul_le_of_le_one_left (hvalues_nonneg player) game.delta_le_one).trans ?_
      exact (Finset.single_le_sum (fun other _ => hvalues_nonneg other)
        (Finset.mem_univ player)).trans hvalues_budget
  have hone (player : game.Player) : values player = 1 := by
    rw [← hstationary player [] hzero, profile.value_eq_average_roundValue]
    simp only [hround [] hzero, game.average_const]
  have hfair (player : game.Player) : values player = game.fairValue := by
    simp [hone, Game.fairValue, hsize]
  have hsupport (history : History game) (hlive : live history) (draw : game.Draw) :=
    passes_at_cutoff history draw (hcutoff history hlive draw (profile.offer history draw))
  have hpass (history : History game) (hlive : live history) (draw : game.Draw) :
      game.Passes (profile.playRound history draw).ballot := by
    by_contra hrejected
    have hdiscount : game.delta = 1 := by
      have h := hround history hlive draw (game.proposer draw)
      rw [Profile.roundValue, Round.payoff, if_neg hrejected,
        hstationary _ _ (hnext history hlive draw hrejected), hone, mul_one] at h
      exact h
    have hreject_all (other : History game) (hother : live other) (otherDraw : game.Draw) :
        ¬ game.Passes (profile.playRound other otherDraw).ballot := by
      intro h
      have hquota := (hsupport other hother otherDraw).mp h
      have hdraw : otherDraw = draw := Subsingleton.elim _ _
      subst otherDraw
      rw [hstationaryOffers hdiscount other hother draw,
        ← hstationaryOffers hdiscount history hlive draw] at hquota
      exact hrejected ((hsupport history hlive draw).mpr hquota)
    have htrunc (horizon : ℕ) (other : History game) (hother : live other) :
        profile.truncatedPayoff (game.proposer draw) horizon other = 0 := by
      induction horizon generalizing other with
      | zero => rfl
      | succ horizon ih =>
        rw [Profile.truncatedPayoff, ← game.average_const 0]
        congr 1
        funext otherDraw
        have h := hreject_all other hother otherDraw
        simp only [Round.payoff, if_neg h, ih _ (hnext other hother otherDraw h), mul_zero]
    have hvalue_zero : profile.value (game.proposer draw) [] = 0 := by
      simp [Profile.value, htrunc _ [] hzero]
    rw [hstationary _ _ hzero, hone] at hvalue_zero
    exact one_ne_zero hvalue_zero
  refine ⟨hfair, hpass, ?_, ?_⟩
  · intro history hlive draw offer player
    simpa only [hfair] using hcutoff history hlive draw offer player
  intro history hlive
  refine ⟨fun _ => ∅, ?_, ?_⟩
  · intro draw
    refine ⟨Finset.notMem_empty _, by simp [hsize], ?_⟩
    intro player
    have hself : player = game.proposer draw := Subsingleton.elim _ _
    rw [if_pos hself, ← round_value_of_pass (hpass history hlive draw)]
    simpa [Game.proposerShare, hsize] using hround history hlive draw player
  · simp [hsize]

/-- Necessity when the hypotheses have been established at every history of the
full representation. -/
theorem stationary_necessity {game : Game} (profile : Profile game)
    (values : game.Player → ℝ) (hsize : 3 ≤ game.n) (hstationary : profile.StationaryValues values)
    (hcutoff : profile.CutoffVoting values) (hopt : profile.OptimalProposalsAt values) :
    RefinedOutcome profile values := by
  have h := stationary_necessity_on_live profile values hsize (fun _ => True) trivial
    (fun _ _ _ _ => trivial) (fun player history _ => hstationary player history)
    (fun history _ => hcutoff history) (fun history _ => hopt history)
  exact ⟨h.values_eq_fair, fun history => h.passes history trivial,
    fun history => h.cutoff_at_fair history trivial,
    fun history => h.allocation history trivial⟩

end

end Bargaining.BaronFerejohn
