import VerifiedTalmud.Catalog

namespace Talmud.SeaChallenge
open Catalog
set_option autoImplicit false

def test (p : Person) (s w m : Prop) := p=«moses» ∧ ((m ↔ s ∧ w))

theorem insufficient (s w m : Prop) (h : test «moses» s w m) (x : s) : (m ↔ w) ∧ (¬m ↔ ¬w) := by
  unfold test at *
  grind

theorem difference (s w : Prop) : (test «moses» s w s ↔ (s → w)) ∧ (test «moses» s w w ↔ (w → s)) := by
  unfold test at *
  grind

end Talmud.SeaChallenge
