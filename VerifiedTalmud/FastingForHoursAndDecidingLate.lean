import VerifiedTalmud.Catalog
/-! 12a:1. The first flag records that he tasted nothing until evening; the second that he resolved to fast beforehand. The case is one who decided to fast only during the day. Had he resolved beforehand, it would be a full fast. -/
namespace Talmud.FastingForHoursAndDecidingLate
open Catalog

def words : List String := ["הא", "דאמרת", "מתענין", "לשעות", "והוא", "שלא", "טעם", "כלום", "עד", "הערב", "א\"ל", "אביי", "הא", "תענית", "מעלייתא", "היא", "לא", "צריכא", "דאימלך", "אימלוכי"]

abbrev fullFast (ateNothing resolvedBefore : Bool) := ateNothing && resolvedBefore
abbrev hoursFast (ateNothing resolvedBefore : Bool) := ateNothing && !resolvedBefore

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 11).take 4 = ["אביי", "הא", "תענית", "מעלייתא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 4).take 6 = ["והוא", "שלא", "טעם", "כלום", "עד", "הערב"]) ∧
    (hoursFast false r = false ∧ hoursFast true false = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 16).take 4 = ["לא", "צריכא", "דאימלך", "אימלוכי"]) ∧
    (fullFast true r = r ∧ hoursFast true r = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.FastingForHoursAndDecidingLate
