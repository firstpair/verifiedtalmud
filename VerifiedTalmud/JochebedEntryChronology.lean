import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 12a:14-15. The passage puts Jochebed’s birth at entry and gives her age as 130. The English explanation supplies 210 years in Egypt and Moses’ eighty.
MODEL: Compare whole-year chronologies with entry as year zero and no rounding. The two explanatory numbers are auxiliary premises.
-/
namespace Talmud.JochebedEntryChronology
open Catalog

def test (v : Person) (child : Person) (stay mothersAge childsAge : Nat) := v=«yokheved» ∧ child=«moses» ∧ stay=mothersAge+childsAge

theorem criterion (m a : Nat) (_h : test «yokheved» «moses» 210 m a) :
    m=130 ↔ a=80 := by
  simp [test,«yokheved»,«moses»] at * <;> grind

theorem boundary (s m a : Nat) (_h : test «yokheved» «moses» s m a) (k : Nat) :
    test «yokheved» «moses» (s+k) 130 (a+k) ↔ m=130 := by
  simp [test,«yokheved»,«moses»] at * <;> grind

end Talmud.JochebedEntryChronology
