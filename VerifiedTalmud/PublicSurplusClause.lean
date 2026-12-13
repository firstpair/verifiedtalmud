import VerifiedTalmud.Catalog
/-! 27a:17–20. Rava’s reply distinguishes a public stipulation by the seven representatives. -/
namespace Talmud.PublicSurplusClause
open Catalog

def free (p : Person) (sale seven assembly stip : Bool) :=
  p = «rava» ∧ (sale = false ∨ (seven = true ∧ assembly = true ∧ stip = true))
theorem sourceMatters (s a t : Bool) :
    (free «rava» false s a t ∧ ¬ free «rava» true s a t) ↔ (s && a && t) = false := by
  cases s <;> cases a <;> cases t <;> simp [free]
theorem conditionMatters (sale s a : Bool) :
    (free «rava» sale s a true ∧ ¬ free «rava» sale s a false) ↔
      sale = true ∧ s = true ∧ a = true := by
  cases sale <;> cases s <;> cases a <;> simp [free]

end Talmud.PublicSurplusClause
