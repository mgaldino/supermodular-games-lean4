import Bargaining.BaronFerejohn.Equilibrium

/-! Check the full type of the main theorem against the independent specification. -/

namespace Bargaining.BaronFerejohn

example : True := by
  have proof := @symmetric_stationary_equilibrium
  guard_hyp proof :~ SymmetricStationaryExistence
  exact True.intro

end Bargaining.BaronFerejohn
