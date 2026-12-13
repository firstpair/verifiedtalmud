import VerifiedTalmud.Catalog

namespace Talmud.PurchasedInheritance
open Catalog
set_option autoImplicit false

def ancestral (p : Person) (d c : Nat) := p=«rabbi-yehudah-b-ilai» ∨ p=«rabbi-meir» ∧ d<c

theorem contrast (d c : Nat) (h : d≠c) : ancestral «rabbi-yehudah-b-ilai» d c ∧ ¬ancestral «rabbi-meir» d c ↔ c<d := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  unfold ancestral at *
  grind

theorem delay (d c k : Nat) (a : ¬ancestral «rabbi-meir» d c) : ancestral «rabbi-meir» d (c+k) ↔ d-c<k := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  unfold ancestral at *
  grind

end Talmud.PurchasedInheritance
