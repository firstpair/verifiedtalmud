import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 13a:25. Rabbi Abbahu reports Rabbi Yohanan’s boundary as one of two possible explanations.
MODEL: Keep the first explanation distinct from the bounded permission in the second. Test which explanation the ruling could require when the exact case remains unknown.
-/
namespace Talmud.AlternativePermissionGrounds
open Catalog

def test (v w : Person) (a f : Prop) := v=«rabbi-abahu» ∧ w=«rabbi-yochanan-b-napacha» ∧ (a ∨ f)

theorem criterion (a f : Prop) (h : test «rabbi-abahu» «rabbi-yochanan-b-napacha» a f) :
    (¬test «rabbi-abahu» «rabbi-yochanan-b-napacha» False f ↔ a ∧ ¬f) ∧ (¬a → f) := by
  simp [test,«rabbi-abahu»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (a f : Prop) :
    test «rabbi-abahu» «rabbi-yochanan-b-napacha» False f ∧ test «rabbi-abahu» «rabbi-yochanan-b-napacha» a False ↔ a ∧ f := by
  simp [test,«rabbi-abahu»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.AlternativePermissionGrounds
