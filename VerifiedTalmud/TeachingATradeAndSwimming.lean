import VerifiedTalmud.Catalog
/-! 30b:11–12. The first flag reads “wife” literally; the others are the father’s duties to marry off his son and to teach him Torah. Both duties hold, so the trade follows either way. The flags record that the skill saves life and that the ruling follows the “some say” of the baraita. -/
namespace Talmud.TeachingATradeAndSwimming
open Catalog

def paragraph11 : List String := ["ללמדו", "אומנות", "מנלן", "אמר", "חזקיה", "דאמר", "קרא", "(קהלת", "ט,", "ט)", "ראה", "חיים", "עם", "אשה", "אשר", "אהבת", "אם", "אשה", "ממש", "היא", "כשם", "שחייב", "להשיאו", "אשה", "כך", "חייב", "ללמדו", "אומנות", "אם", "תורה", "היא", "כשם", "שחייב", "ללמדו", "תורה", "כך", "חייב", "ללמדו", "אומנות"]
def paragraph12 : List String := ["ויש", "אומרים", "אף", "להשיטו", "בנהר", "מאי", "טעמא", "חיותיה", "הוא"]

def words : List String := paragraph11 ++ paragraph12
abbrev tradeDerived (readAsWife wifeDuty torahDuty : Bool) := if readAsWife then wifeDuty else torahDuty
abbrev mustTeach (lifesaving someSay : Bool) := lifesaving && someSay

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 3).take 3 = ["אמר", "חזקיה", "דאמר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 20).take 8 = ["כשם", "שחייב", "להשיאו", "אשה", "כך", "חייב", "ללמדו", "אומנות"]) ∧
    (tradeDerived r true true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 39).take 9 = ["ויש", "אומרים", "אף", "להשיטו", "בנהר", "מאי", "טעמא", "חיותיה", "הוא"]) ∧
    (mustTeach true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TeachingATradeAndSwimming
