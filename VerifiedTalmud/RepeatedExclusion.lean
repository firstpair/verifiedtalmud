import VerifiedTalmud.Catalog

namespace Talmud.RepeatedExclusion
open Catalog
set_option autoImplicit false

def demand (p : Person) (earlier : Nat) (released sold : Prop) :=
  p = «rabbi-chiyya» ∧ 2 ≤ earlier ∧ ¬released ∧ ¬sold

theorem trigger (a b : Nat) (r s : Prop) :
    ¬demand «rabbi-chiyya» a r s ∧ demand «rabbi-chiyya» (a+b) r s ↔
    a < 2 ∧ 2-a ≤ b ∧ ¬r ∧ ¬s := by
  unfold demand
  grind

theorem remedy (n : Nat) (h : 2 ≤ n) (r s : Prop) :
    ¬demand «rabbi-chiyya» n r s ↔ r ∨ s := by
  unfold demand
  grind

end Talmud.RepeatedExclusion
