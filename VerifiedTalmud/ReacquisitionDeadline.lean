import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 3:1:5. Rabbi Abbahu reports Rabbi Yohanan’s distinction between buying back before and after the deferred dedication.
MODEL: Take the end of thirty days as the boundary. Measure elapsed whole days since declaration, with sale s and wait t to buy back. Exclude the boundary from the after-case interpretation.
-/
namespace Talmud.ReacquisitionDeadline
open Catalog

def test (v w : Person) (s t : Nat) := v=«rabbi-abahu» ∧ w=«rabbi-yochanan-b-napacha» ∧ (s<30 ∧ s+t<30)

theorem criterion (s t : Nat) :
    test «rabbi-abahu» «rabbi-yochanan-b-napacha» s t ↔ s<30 ∧ t<30-s := by
  simp [test,«rabbi-abahu»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (s t u : Nat) (h : test «rabbi-abahu» «rabbi-yochanan-b-napacha» s t) :
    ¬test «rabbi-abahu» «rabbi-yochanan-b-napacha» s (t+u) ↔ 30-(s+t)≤u := by
  simp [test,«rabbi-abahu»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.ReacquisitionDeadline
