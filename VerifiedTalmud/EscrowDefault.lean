import VerifiedTalmud.Catalog

namespace Talmud.EscrowDefault
open Catalog
set_option autoImplicit false

def exposure (person : Person) (d p : Nat) := if person=«rabbi-yose-b-chalafta» then d else d-p

theorem excess (d p : Nat) (h : p≤d) : exposure «rabbi-yose-b-chalafta» d p - exposure «rabbi-yehudah-b-ilai» d p=p := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold exposure at *
  grind

theorem order (d p q : Nat) (x : p≤d) (y : q≤d) : (exposure «rabbi-yehudah-b-ilai» d p < exposure «rabbi-yehudah-b-ilai» d q ↔ q<p) ∧ exposure «rabbi-yose-b-chalafta» d p=exposure «rabbi-yose-b-chalafta» d q := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold exposure at *
  grind

end Talmud.EscrowDefault
