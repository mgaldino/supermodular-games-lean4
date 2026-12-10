import Bargaining.BaronFerejohn.Basic

/-! The existence claim and equilibrium outcomes in Baron and Ferejohn (1989), Proposition 3. -/

namespace Bargaining.BaronFerejohn

/-- Observable properties of the canonical symmetric stationary profile under closed rule. -/
structure SymmetricStationaryOutcome {game : Game} (profile : Profile game) : Prop where
  uniformRecognition : ∀ player, game.average
    (fun draw => if game.proposer draw = player then 1 else 0) = 1 / (game.n : ℝ)
  stationaryOffers : ∀ first second draw, profile.offer first draw = profile.offer second draw
  symmetricOffers : ∀ history (relabel draw : game.Draw) player,
    (profile.offer history (relabel * draw)).val (relabel player) =
      (profile.offer history draw).val player
  thresholdVoting : ∀ history draw offer ballot player,
    profile.vote history draw offer ballot player =
      decide (game.delta / (game.n : ℝ) ≤ offer.val player)
  continuationValue : ∀ player history, profile.value player history = 1 / (game.n : ℝ)
  allocation : ∀ history draw, ∃ invited : Finset game.Player,
    game.proposer draw ∉ invited ∧ invited.card = game.n / 2 ∧
    (profile.offer history draw).val (game.proposer draw) =
      1 - (game.n / 2 : ℕ) * (game.delta / (game.n : ℝ)) ∧
    ∀ player, player ≠ game.proposer draw →
      (profile.offer history draw).val player =
        if player ∈ invited then game.delta / (game.n : ℝ) else 0
  immediateApproval : ∀ history draw, game.Passes (profile.playRound history draw).ballot
  proposerAdvantage : ∀ history draw player, player ≠ game.proposer draw →
    (profile.offer history draw).val player <
      (profile.offer history draw).val (game.proposer draw)

/-- The statement fixed independently of the equilibrium construction and its proof. -/
def SymmetricStationaryExistence : Prop :=
  ∀ game : Game, 3 ≤ game.n → ∃ profile : Profile game,
    IsSubgamePerfect profile ∧ SymmetricStationaryOutcome profile

end Bargaining.BaronFerejohn
