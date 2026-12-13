import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 28a:13. The settlement assigns three Sabbaths to Rabban Gamliel and one to Rabbi Elazar ben Azarya in place of equal alternation.
MODEL: Count complete four-Sabbath cycles without absences.
-/
namespace Talmud.PresidencyLectureCycle
open Catalog

def test (v : Person) (cycles turns : Nat) := v=«rabban-gamliel» ∧ turns=3*cycles ∨ v=«rabbi-elazar-b-azaryah» ∧ turns=cycles

theorem criterion (c a b : Nat) (h : test «rabban-gamliel» c a) (k : test «rabbi-elazar-b-azaryah» c b) :
    a+b=4*c ∧ a-b=2*c := by
  simp [test,«rabban-gamliel»,«rabbi-elazar-b-azaryah»] at * <;> grind

theorem boundary (c a b x : Nat) (h : test «rabban-gamliel» c a) (k : test «rabbi-elazar-b-azaryah» c b) (q : x≤a) :
    a-x=b+x ↔ x=c := by
  simp [test,«rabban-gamliel»,«rabbi-elazar-b-azaryah»] at * <;> grind

end Talmud.PresidencyLectureCycle
