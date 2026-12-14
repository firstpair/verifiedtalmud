import VerifiedTalmud.Catalog
/-! 9b:13–15. The number is how many of the two variable months are full. Both full gives 356 days, a shift of six; both deficient 352, a shift of two; one of each 354, a shift of four. Shmuel, whose view this is, is not named in the Hebrew of the span. In vows one follows ordinary speech and most years, so the count is 354 whatever the actual year; solar years count 365. -/
namespace Talmud.YearLengthsAndTheNaziritesYear
open Catalog

def paragraph13 : List String := ["הא", "כיצד", "שניהם", "מלאין", "ששה", "שניהם", "חסירין", "שנים", "אחד", "מלא", "ואחד", "חסר", "ארבעה"]
def paragraph14 : List String := ["מיתיבי", "הריני", "נזיר", "כימות", "החמה", "מונה", "נזירות", "ג'", "מאות", "וששים", "וחמשה", "ימים", "כמנין", "ימות", "החמה", "כימות", "הלבנה", "מונה", "נזירות", "ג'", "מאות", "וחמשים", "וארבעה", "ימים", "כמנין", "ימות", "הלבנה", "ואם", "איתא", "זימנין", "דמשכחת", "לה", "ששה"]
def paragraph15 : List String := ["בנדרים", "הלך", "אחר", "לשון", "בני", "אדם", "ורוב", "שנים"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev yearDays (fullOfTwo : Nat) : Nat := 352 + 2 * fullOfTwo
abbrev weekShift (fullOfTwo : Nat) : Nat := yearDays fullOfTwo % 7
abbrev naziriteDays (solar : Bool) (fullOfTwo : Nat) : Nat := if solar then 365 else 354

theorem textualCase  :
    ((words.drop 2).take 11 = ["שניהם", "מלאין", "ששה", "שניהם", "חסירין", "שנים", "אחד", "מלא", "ואחד", "חסר", "ארבעה"]) ∧
    (weekShift 2 = 6 ∧ weekShift 0 = 2 ∧ weekShift 1 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 46).take 8 = ["בנדרים", "הלך", "אחר", "לשון", "בני", "אדם", "ורוב", "שנים"]) ∧
    (naziriteDays false 2 = 354 ∧ yearDays 2 = 356 ∧ naziriteDays true 0 = 365) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YearLengthsAndTheNaziritesYear
