import VerifiedTalmud.Catalog
/-! 68a:1–2. The present test concerns fitness even for a resident alien. Restrict the inquiry to the carcass prohibition. Rabbi Meir’s proposed answer preserves a prohibition already acquired. Both exclude meat that was rancid from the outset for different reasons. -/
namespace Talmud.RancidAtDeathOrOnlyLater
open Catalog

def paragraph1 : List String := ["שאין", "ראויה", "לגר", "אינה", "קרויה", "נבלה"]
def paragraph2 : List String := ["ור\"מ", "ההוא", "למעוטי", "סרוחה", "מעיקרא", "ור\"ש", "סרוחה", "מעיקרא", "לא", "צריכא", "מיעוטא", "עפרא", "בעלמא", "הוא"]

def words : List String := paragraph1 ++ paragraph2
abbrev forbidden (meir initiallyFit nowFit : Bool) := initiallyFit && (meir || nowFit)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 6).take 1 = ["ור\"מ"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 11).take 1 = ["ור\"ש"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 6 = ["שאין", "ראויה", "לגר", "אינה", "קרויה", "נבלה"]) ∧
    (forbidden false i false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i n : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 5 = ["ור\"מ", "ההוא", "למעוטי", "סרוחה", "מעיקרא"] ∧
     (words.drop 11).take 6 = ["ור\"ש", "סרוחה", "מעיקרא", "לא", "צריכא", "מיעוטא"]) ∧
    (forbidden true i n ≠ forbidden false i n ↔ i = true ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases n <;> decide

end Talmud.RancidAtDeathOrOnlyLater
