# Exact integer counterchecks for the converse and the private invitation lottery.
# Value vectors are on a finite grid. No inference about omitted values uses this grid.

compositions <- function(parts, total) {
  if (parts == 1L) {
    return(matrix(total, ncol = 1L))
  }
  do.call(rbind, lapply(0:total, function(first) {
    cbind(first, compositions(parts - 1L, total - first))
  }))
}

converse_cases <- 0L
for (n in c(1L, 3L, 5L, 7L)) {
  denominator <- if (n == 3L) 12L else 2L * n
  # At n = 7 a one-token fair share is enough to probe skewed values and ties.
  if (n == 7L) denominator <- n
  candidates <- compositions(n + 1L, denominator)[, seq_len(n), drop = FALSE]
  players <- seq_len(n)
  m <- n %/% 2L
  pie <- 4L * denominator
  coalitions <- lapply(players, function(proposer) {
    combn(setdiff(players, proposer), m, simplify = FALSE)
  })

  for (discount_numerator in 0:4) {
    feasible_count <- 0L
    for (row in seq_len(nrow(candidates))) {
      values <- candidates[row, ]
      prices <- discount_numerator * values
      best_by_proposer <- lapply(players, function(proposer) {
        costs <- vapply(coalitions[[proposer]], function(invited) sum(prices[invited]), 0)
        retained <- pie - min(costs)
        stopifnot(retained > 0L, retained >= prices[proposer])
        if (n > 1L && all(values > 0L)) stopifnot(retained > prices[proposer])
        lapply(coalitions[[proposer]][costs == min(costs)], function(invited) {
          shares <- numeric(n)
          shares[proposer] <- retained
          shares[invited] <- prices[invited]
          stopifnot(sum(shares >= prices) >= m + 1L, sum(shares) == pie)
          shares
        })
      })
      bounds <- lapply(best_by_proposer, function(offers) {
        offers <- do.call(rbind, offers)
        rbind(apply(offers, 2L, min), apply(offers, 2L, max))
      })
      bounds <- Reduce(`+`, bounds)
      # Any lottery over best offers must satisfy the coordinatewise bounds.
      # A zero value is impossible because that player is sometimes proposer.
      required_sum <- 4L * n * values
      possible <- all(values > 0L) && sum(required_sum) == n * pie &&
        all(required_sum >= bounds[1L, ] & required_sum <= bounds[2L, ])
      if (possible) {
        stopifnot(all(n * values == denominator))
        feasible_count <- feasible_count + 1L
      }
      converse_cases <- converse_cases + 1L
    }
    stopifnot(feasible_count == 1L)
  }
}

permutations <- function(labels) {
  if (length(labels) == 1L) return(matrix(labels, nrow = 1L))
  do.call(rbind, lapply(labels, function(first) {
    cbind(first, permutations(setdiff(labels, first)))
  }))
}

draw_cases <- 0L
for (n in c(1L, 3L, 5L, 7L)) {
  players <- seq_len(n)
  m <- n %/% 2L
  draws <- permutations(players)
  expected_coalitions <- choose(n - 1L, m)
  cyclic_invitations <- lapply(players, function(proposer) (proposer + seq_len(m) - 1L) %% n + 1L)
  stopifnot(all(tabulate(unlist(cyclic_invitations), n) == m))
  for (proposer in players) {
    conditional_draws <- draws[draws[, 1L] == proposer, seq_len(m) + 1L, drop = FALSE]
    comparable <- apply(conditional_draws, 1L, function(partners) paste(sort(partners), collapse = ","))
    counts <- table(comparable)
    stopifnot(nrow(conditional_draws) * n == nrow(draws), length(counts) == expected_coalitions,
      all(as.numeric(counts) * expected_coalitions == nrow(conditional_draws)))
  }
  draw_cases <- draw_cases + nrow(draws)
}

# In the singleton example, the initial zero offer is rejected at cutoff one.
# With a common discount of one, the accepted full offer one session later pays
# the same as the immediate full offer. A strictly smaller discount breaks that tie.
discounts <- (0:4) / 4
first_session <- cbind(immediate = 1, next_session = discounts)
stopifnot(identical(first_session[, "immediate"] == first_session[, "next_session"],
  discounts == 1))

cat(sprintf("Checked %d value/discount cases and %d recognition/coalition draws.\n",
  converse_cases, draw_cases))
