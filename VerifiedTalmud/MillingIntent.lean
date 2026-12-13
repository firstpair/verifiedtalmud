import VerifiedTalmud.Catalog

namespace Talmud.MillingIntent
open Catalog
set_option autoImplicit false

/- Ordinary grain count with one seah of terumah. Keep the
   generalization about additions distinct from the milling discussion. -/
def addition (p : Person) (before extra : Nat) (intent : Prop) :=
  p = «rabbi-yochanan-b-napacha» ∧ 100 ≤ before+extra ∧ ¬intent

theorem exact_deficit (n k : Nat) (deliberate : Prop) :
    addition «rabbi-yochanan-b-napacha» n k deliberate ↔
      100-n ≤ k ∧ ¬deliberate := by
  simp [addition]
  grind

theorem intent_matters (n k : Nat) :
    addition «rabbi-yochanan-b-napacha» n k False ∧
     ¬addition «rabbi-yochanan-b-napacha» n k True ↔ 100 ≤ n+k := by
  simp [addition]

theorem scale_invariant (n k : Nat) (factor : Nat) (h : 0 < factor) :
    100*factor ≤ (n+k)*factor ↔ addition «rabbi-yochanan-b-napacha» n k False := by
  rw [Nat.mul_le_mul_right_iff h]
  simp [addition]

end Talmud.MillingIntent
