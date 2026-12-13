import VerifiedTalmud.Catalog

namespace Talmud.NarrowPartition
open Catalog
set_option autoImplicit false

def allows (reporter : Person) (width : Nat) :=
  4 ≤ width ∨ reporter = «rav-zera»

theorem split (w : Nat) :
    (allows «rav-zera» w ∧ ¬allows «rabbi-abba» w) ↔ w < 4 := by
  have h : «rav-zera» ≠ «rabbi-abba» := by decide
  unfold allows
  grind

theorem widen (w n : Nat) :
    (¬allows «rabbi-abba» w ∧ allows «rabbi-abba» (w+n)) ↔ w < 4 ∧ 4-w ≤ n := by
  have h : «rav-zera» ≠ «rabbi-abba» := by decide
  unfold allows
  grind

end Talmud.NarrowPartition
