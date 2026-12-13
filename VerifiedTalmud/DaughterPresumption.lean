import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 13b:12-13. Rabbi Yoḥanan extends the mother’s determination to her daughter. Rabbi Elazar distinguishes their presumptions.
MODEL: Keep the mother’s claim and the daughter’s absence of a prior presumption fixed. Compare favorable outcomes.
-/
namespace Talmud.DaughterPresumption
open Catalog

def test (v : Person) (mother daughter : Prop) := (daughter ↔ (mother ∧ v=«rabbi-yochanan-b-napacha»))

theorem gap (m d : Prop) :
    (test «rabbi-yochanan-b-napacha» m d ∧ ¬test «rabbi-elazar-b-pedat» m d) ↔ m ∧ d := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem common (m d : Prop) :
    (test «rabbi-yochanan-b-napacha» m d ∧ test «rabbi-elazar-b-pedat» m d) ↔ ¬m ∧ ¬d := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-pedat»] at * <;> grind

end Talmud.DaughterPresumption
