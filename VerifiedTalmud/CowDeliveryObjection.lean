import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 7:6:4. Rabbi Elazar proposes a Hebrew servant. Rabbi Yoḥanan allows the alternative of opening the gate for independent movement.
MODEL: Compare available answers to the proposed inference. No claim about liability outside the cited delivery.
-/
namespace Talmud.CowDeliveryObjection
open Catalog

def test (v : Person) (hebrew opens independent : Prop) := v=«rabbi-elazar-b-pedat» ∧ hebrew ∨ v=«rabbi-yochanan-b-napacha» ∧ (hebrew ∨ opens ∧ independent)

theorem criterion (h o i : Prop) :
    test «rabbi-yochanan-b-napacha» h o i ∧ ¬test «rabbi-elazar-b-pedat» h o i ↔ ¬h ∧ o ∧ i := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (h o : Prop) :
    (∀ i : Prop, test «rabbi-elazar-b-pedat» h o i ↔ test «rabbi-yochanan-b-napacha» h o i) ↔ h ∨ ¬o := by
  constructor
  · intro k
    have p := k True
    simp [test,«rabbi-elazar-b-pedat»,«rabbi-yochanan-b-napacha»] at p <;> grind
  · intro k i
    simp [test,«rabbi-elazar-b-pedat»,«rabbi-yochanan-b-napacha»] <;> grind

end Talmud.CowDeliveryObjection
