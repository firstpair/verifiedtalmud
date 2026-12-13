import VerifiedTalmud.Catalog

namespace Talmud.WaterFlask
open Catalog
set_option autoImplicit false

/-! DISPUTE the corrected flask clause. Use whole log, at least three.
The exact-volume interpretation follows the supplied English reading. -/
def subject (p : Person) (n : Nat) :=
  (p = «rabbi-shimon-b-lakish» ∧ n = 3) ∨
  (p = «rabbi-yochanan-b-napacha» ∧ 3 ≤ n)

theorem dispute (n : Nat) :
    (subject «rabbi-yochanan-b-napacha» n ∧ ¬subject «rabbi-shimon-b-lakish» n)
    ↔ 3 < n := by
  have : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold subject
  grind

theorem fill (x y : Nat) (h : 3 ≤ x) :
    (subject «rabbi-shimon-b-lakish» x ∧ ¬subject «rabbi-shimon-b-lakish» (x+y))
      ↔ x = 3 ∧ 0 < y := by
  simp [subject,show «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» by decide]
  omega

theorem no_common_minimum :
    ¬∃ m, ∀ n, 3 ≤ n → (subject «rabbi-shimon-b-lakish» n ↔ m ≤ n) := by
  rintro ⟨m,h⟩
  have a := h 3 (by decide)
  have b := h 4 (by decide)
  simp [subject,show «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» by decide] at a b
  omega

end Talmud.WaterFlask
