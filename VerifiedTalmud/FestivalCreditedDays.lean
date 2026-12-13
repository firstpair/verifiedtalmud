import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 20a:4-5. Rabbi Yoḥanan and Rabbi Elazar count festival days toward thirty even for burial during the festival. The seven days follow it.
MODEL: Let f be days actually credited and d elapsed after the festival, ignoring later interruptions.
-/
namespace Talmud.FestivalCreditedDays
open Catalog

def test (v : Person) (f d : Nat) := (v=«rabbi-yochanan-b-napacha» ∨ v=«rabbi-elazar-b-pedat») ∧ 7≤d ∧ 30≤f+d

theorem criterion (f d : Nat) :
    test «rabbi-yochanan-b-napacha» f d ↔ max 7 (30-f)≤d := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-pedat»] at * <;> omega

theorem boundary (f : Nat) :
    test «rabbi-elazar-b-pedat» f 7 ↔ 23≤f := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-pedat»] at * <;> grind

end Talmud.FestivalCreditedDays
