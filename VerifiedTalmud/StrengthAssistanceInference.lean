import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 62a:8. The two incidents concern Rabbi Abbahu and Rabbi Yohanan receiving assistance yet raising their supporters.
MODEL: Test the inference from routine help to inability against demonstrated capacity in an emergency. Treat the incidents as parallel instances, not as a general physiological claim.
-/
namespace Talmud.StrengthAssistanceInference
open Catalog

def test (v w : Person) (h a : Prop) := v=«rabbi-abahu» ∧ w=«rabbi-yochanan-b-napacha» ∧ ((h → ¬a))

theorem criterion (h a : Prop) :
    (¬test «rabbi-abahu» «rabbi-yochanan-b-napacha» h a ↔ h ∧ a) := by
  simp [test,«rabbi-abahu»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (h a b c : Prop) :
    (¬test «rabbi-abahu» «rabbi-yochanan-b-napacha» (h ∧ b) (a ∧ c) ↔ ¬test «rabbi-abahu» «rabbi-yochanan-b-napacha» h a ∧ ¬test «rabbi-abahu» «rabbi-yochanan-b-napacha» b c) := by
  simp [test,«rabbi-abahu»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.StrengthAssistanceInference
