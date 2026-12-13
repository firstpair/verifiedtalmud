import VerifiedTalmud.Catalog

namespace Talmud.NamedDeposit
open Catalog
set_option autoImplicit false

def recipient (s g k : Prop) := ((s → k) ∧ (g → ¬k))

theorem contrast (s g k : Prop) (x : recipient s g k) (h : s ∨ g) : ¬(s ∧ g) ∧ (s ↔ k) := by
  unfold recipient at *
  grind

theorem ambiguity (s g : Prop) : (recipient s g True ∧ recipient s g False) ↔ ¬s ∧ ¬g := by
  unfold recipient at *
  grind

end Talmud.NamedDeposit
