import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 7:5:5. Eliezer requires dilution and Yose ben Ḥanina reports agreement of the Sages for the blessing cup.
MODEL: Use positive integral units for any amount of added water. The second test represents the Sages as reported.
-/
namespace Talmud.BlessingCupWater
open Catalog

def test (v : Person) (cup : Prop) (water : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ 0<water ∨ v=«rabbi-yose-b-chanina» ∧ (cup → 0<water)

theorem criterion (c : Prop) (w : Nat) :
    test «rabbi-yose-b-chanina» c w ∧ ¬test «rabbi-eliezer-b-hyrcanus» c w ↔ ¬c ∧ w=0 := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yose-b-chanina»] at * <;> grind

theorem boundary (c : Prop) (w : Nat) :
    test «rabbi-eliezer-b-hyrcanus» c (w+1) ∧ test «rabbi-yose-b-chanina» c (w+1) ∧ ¬test «rabbi-yose-b-chanina» c w ↔ c ∧ w=0 := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yose-b-chanina»] at * <;> grind

end Talmud.BlessingCupWater
