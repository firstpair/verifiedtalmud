import VerifiedTalmud.Catalog

namespace Talmud.OrphanSales
open Catalog
set_option autoImplicit false

/- A private-sale exception to a general exclusion. The quantity
   comparison abstracts the English explanation of potential loss. -/
def exceptionCase (via : Person) (orphans : Prop) (supply use : Nat) :=
  via = «rav-sheshet» ∧ orphans ∧ use < supply

theorem necessary_loss (o : Prop) (n k : Nat) :
    exceptionCase «rav-sheshet» o n k ↔ o ∧ 0 < n-k := by
  simp [exceptionCase]
  omega

theorem loss_bound (n u sold : Nat)
    (h : exceptionCase «rav-sheshet» True n u) :
    (n ≤ u+sold ↔ n-u ≤ sold) ∧ (sold = 0 → u+sold < n) := by
  have := h.2.2
  omega

theorem other_owner (n u : Nat) (h : u < n) :
    exceptionCase «rav-sheshet» True n u ∧
      ¬exceptionCase «rav-sheshet» False n u := by
  simp [exceptionCase,h]

end Talmud.OrphanSales
