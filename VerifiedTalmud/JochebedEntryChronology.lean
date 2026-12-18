import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 12a:14-15. The passage puts Jochebed’s birth at entry and gives her age as 130. The English explanation supplies 210 years in Egypt and Moses’ eighty.
MODEL: Compare whole-year chronologies with entry as year zero and no rounding. The two explanatory numbers are auxiliary premises.
-/
namespace Talmud.JochebedEntryChronology
open Catalog

def test (v : Person) (child : Person) (stay mothersAge childsAge : Nat) := v=«yokheved» ∧ child=«moses» ∧ stay=mothersAge+childsAge

def attribution14 : List String := ["את", "בת", "לוי", "אפשר", "בת", "מאה", "ושלשים", "שנה", "הויא", "וקרי", "לה", "בת", "דא\"ר", "חמא", "בר'", "חנינא", "זו", "יוכבד", "שהורתה", "בדרך", "ולידתה", "בין", "החומות", "שנאמר", "(במדבר", "כו,", "נט)", "אשר", "ילדה", "אותה", "ללוי", "במצרים"]

def participant (p : Person) : Bool :=
  if p = «rabbi-hama-b-r-hanina» then decide ((attribution14.drop 13).take 3 = ["חמא", "בר'", "חנינא"]) else
  if p = «levi» then decide ((attribution14.drop 30).take 1 = ["ללוי"]) else
  false

theorem criterion (m a : Nat) (_h : test «yokheved» «moses» 210 m a) :
    (participant «rabbi-hama-b-r-hanina» = true ∧
     participant «levi» = true) ∧
    (m=130 ↔ a=80) := by
  refine ⟨by decide, ?_⟩
  simp [test,«yokheved»,«moses»] at * <;> grind

theorem boundary (s m a : Nat) (_h : test «yokheved» «moses» s m a) (k : Nat) :
    (participant «rabbi-hama-b-r-hanina» = true ∧
     participant «levi» = true) ∧
    (test «yokheved» «moses» (s+k) 130 (a+k) ↔ m=130) := by
  refine ⟨by decide, ?_⟩
  simp [test,«yokheved»,«moses»] at * <;> grind

end Talmud.JochebedEntryChronology
