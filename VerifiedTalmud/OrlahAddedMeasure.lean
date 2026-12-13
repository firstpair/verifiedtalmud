import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Orlah 2:1:8. Eliezer requires an added seah and Joshua accepts any positive addition.
MODEL: Measure extra material above the shared baseline in any integral subdivision of a seah.
-/
namespace Talmud.OrlahAddedMeasure
open Catalog

def test (v : Person) (unit extra : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ unit≤extra ∨ v=«rabbi-yehoshua-b-hananyah» ∧ 0<extra

theorem criterion (u e : Nat) :
    test «rabbi-yehoshua-b-hananyah» u e ∧ ¬test «rabbi-eliezer-b-hyrcanus» u e ↔ 0<e ∧ e<u := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (u e : Nat) (_h : 0<u) (_k : ¬test «rabbi-eliezer-b-hyrcanus» u e) :
    test «rabbi-eliezer-b-hyrcanus» u (e+1) ↔ e+1=u := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.OrlahAddedMeasure
