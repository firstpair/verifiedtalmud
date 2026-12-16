import VerifiedTalmud.Catalog
/-! 37a:8–11. With monetary payment fixed as one component, the first view excludes combination with either capital punishment or lashes for the same act. He permits payment together with lashes. He retains the exclusion for a capital case and uses the second verse for a different pairing on 37b. -/
namespace Talmud.WhyTwoPenaltyVersesAreNeeded
open Catalog

def paragraph8 : List String := ["שנא'", "(שמות", "כא,", "כב)", "ולא", "יהיה", "אסון", "ענוש", "יענש", "וכו':", "והא", "מהכא", "נפקא", "מהתם", "נפקא", "(דברים", "כה,", "ב)", "כדי", "רשעתו", "משום", "רשעה", "אחת", "אתה", "מחייבו", "ואי", "אתה", "מחייבו", "משום", "שתי", "רשעיות"]
def paragraph9 : List String := ["חדא", "במיתה", "וממון", "וחדא", "במלקות", "וממון", "וצריכא", "דאי", "אשמעינן", "מיתה", "וממון", "משום", "דאיכא", "איבוד", "נשמה", "אבל", "מלקות", "וממון", "דליכא", "איבוד", "נשמה", "אימא", "לא"]
def paragraph10 : List String := ["ואי", "אשמעינן", "מלקות", "וממון", "משום", "דלא", "חמיר", "איסוריה", "אבל", "מיתה", "וממון", "דחמיר", "איסוריה", "אימא", "לא", "צריכא"]
def paragraph11 : List String := ["ולרבי", "מאיר", "דאמר", "לוקה", "ומשלם", "תרתי", "למה", "לי", "חדא", "במיתה", "וממון"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev combine307 (meir capital : Bool) := meir && !capital

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 70).take 2 = ["ולרבי", "מאיר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 20).take 11 = ["משום", "רשעה", "אחת", "אתה", "מחייבו", "ואי", "אתה", "מחייבו", "משום", "שתי", "רשעיות"] ∧
     (words.drop 31).take 6 = ["חדא", "במיתה", "וממון", "וחדא", "במלקות", "וממון"]) ∧
    (combine307 false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 70).take 11 = ["ולרבי", "מאיר", "דאמר", "לוקה", "ומשלם", "תרתי", "למה", "לי", "חדא", "במיתה", "וממון"]) ∧
    (combine307 true c ≠ combine307 false c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WhyTwoPenaltyVersesAreNeeded
