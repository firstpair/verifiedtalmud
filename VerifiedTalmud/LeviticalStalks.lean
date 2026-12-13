import VerifiedTalmud.Catalog
/-! 35b:6–8. The Levite has taken the first tithe before the priest. Compare the remaining dues at each of the two stages. -/
namespace Talmud.LeviticalStalks
open Catalog

inductive Due where | great | titheShare deriving DecidableEq
def owed (p : Person) (piled : Bool) (d : Due) :=
  d = .titheShare ∨ (p = «abaye» ∧ piled = true)
theorem extra (d : Due) :
    (owed «abaye» true d ∧ ¬ owed «rabbi-shimon-b-lakish» false d) ↔ d = .great := by
  cases d <;> simp [owed]
theorem common (d : Due) :
    (owed «abaye» true d ∧ owed «rabbi-shimon-b-lakish» false d) ↔ d = .titheShare := by
  cases d <;> simp [owed]
theorem hundredth (n : Nat) : owed «rabbi-shimon-b-lakish» false .titheShare ∧ ((100*n)/10)/10 = n := by
  constructor
  · exact Or.inl rfl
  · omega

end Talmud.LeviticalStalks
