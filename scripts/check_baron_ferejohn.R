# Exact arithmetic checks. One unit of the pie is represented by 4 * n tokens,
# so the five discount factors and the model's vote prices have integer payoffs.
allocations <- function(players, available) {
  if (players == 1L) {
    return(matrix(available, ncol = 1L))
  }
  do.call(rbind, lapply(0:available, function(share) {
    cbind(share, allocations(players - 1L, available - share))
  }))
}

symmetry_cases <- 0L
for (n in 3:8) {
  pie <- 4L * n
  quota <- n %/% 2L + 1L
  for (price in 0:4) {
    offers <- lapply(seq_len(n), function(proposer) {
      invited <- combn(setdiff(seq_len(n), proposer), quota - 1L, simplify = FALSE)
      t(vapply(invited, function(partners) {
        share <- integer(n)
        share[partners] <- price
        share[proposer] <- pie - sum(share)
        stopifnot(share[proposer] > max(share[-proposer]))
        share
      }, integer(n)))
    })
    offers <- do.call(rbind, offers)
    stopifnot(
      all(offers >= 0L), all(rowSums(offers) == pie),
      all(rowSums(offers >= price) >= quota),
      all(n * colSums(offers) == pie * nrow(offers))
    )
    symmetry_cases <- symmetry_cases + 1L
  }
}

proposal_cases <- 0L
voting_cases <- 0L
for (n in 3:4) {
  pie <- 4L * n
  quota <- n %/% 2L + 1L
  # The last category absorbs the unspent budget.
  offers <- allocations(n + 1L, pie)[, seq_len(n), drop = FALSE]
  for (price in 0:4) {
    yes <- offers >= price
    other_yes <- rowSums(yes[, -1L, drop = FALSE])
    for (proposer_yes in c(FALSE, TRUE)) {
      deviation_payoff <- ifelse(other_yes + proposer_yes >= quota, offers[, 1L], price)
      stopifnot(all(deviation_payoff <= pie - (quota - 1L) * price))
      proposal_cases <- proposal_cases + nrow(offers)
    }
    stopifnot(any(other_yes + 1L >= quota & offers[, 1L] == pie - (quota - 1L) * price))

    for (voter in seq_len(n)) {
      remaining <- seq_len(n) > voter
      later_yes <- rowSums(yes[, remaining, drop = FALSE])
      # Every count is possible for the public prefix, including off-path votes.
      for (earlier_yes in 0:(voter - 1L)) {
        payoff_yes <- ifelse(earlier_yes + later_yes + 1L >= quota, offers[, voter], price)
        payoff_no <- ifelse(earlier_yes + later_yes >= quota, offers[, voter], price)
        cutoff_payoff <- ifelse(yes[, voter], payoff_yes, payoff_no)
        stopifnot(all(cutoff_payoff == pmax(payoff_yes, payoff_no)))
        voting_cases <- voting_cases + nrow(offers)
      }
    }
  }
}

cat(sprintf(
  paste("Verified %d size/discount combinations, %d proposal/ballot comparisons",
    "and %d voting comparisons after public prefixes.\n"),
  symmetry_cases, proposal_cases, voting_cases
))
