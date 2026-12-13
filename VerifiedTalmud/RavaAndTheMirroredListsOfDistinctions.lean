import VerifiedTalmud.Catalog
/-! 35a:2–3. Compare the thirteen words beginning with the first contrast in each half. Their Hebrew letters and order agree through the direction contrast. This compares the lists, not the two monetary conclusions. The five words after each list exchange the first and fourth words while keeping the other three positions fixed. Compare Hebrew letters rather than pointing. -/
namespace Talmud.RavaAndTheMirroredListsOfDistinctions
open Catalog

def paragraph2 : List String := ["אמר", "רבא", "ומי", "איכא", "למ\"ד", "חייבי", "מיתות", "שוגגין", "חייבים", "והא", "תנא", "דבי", "חזקיה", "מכה", "אדם", "ומכה", "בהמה"]
def paragraph3 : List String := ["מה", "מכה", "בהמה", "לא", "חילקת", "בו", "בין", "בשוגג", "בין", "במזיד", "בין", "מתכוין", "לשאין", "מתכוין", "בין", "דרך", "ירידה", "לדרך", "עלייה", "לפוטרו", "ממון", "אלא", "לחייבו", "ממון", "אף", "מכה", "אדם", "לא", "תחלוק", "בו", "בין", "בשוגג", "בין", "במזיד", "בין", "מתכוין", "לשאין", "מתכוין", "בין", "דרך", "ירידה", "לדרך", "עלייה", "לחייבו", "ממון", "אלא", "לפוטרו", "ממון"]

def words : List String := paragraph2 ++ paragraph3
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def clause := 23
def second := 41+6

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 23).take 13 = ["בין", "בשוגג", "בין", "במזיד", "בין", "מתכוין", "לשאין", "מתכוין", "בין", "דרך", "ירידה", "לדרך", "עלייה"]) ∧
    (((words.drop clause).take 13).map letters = ((words.drop second).take 13).map letters ∧ 13 ≤ second-clause) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 36).take 5 = ["לפוטרו", "ממון", "אלא", "לחייבו", "ממון"] ∧
     (words.drop 60).take 5 = ["לחייבו", "ממון", "אלא", "לפוטרו", "ממון"]) ∧
    (let a := ((words.drop (clause+13)).take 5).map letters; let b := ((words.drop (second+13)).take 5).map letters; b.length = 5 ∧ a[0]? = b[3]? ∧ a[3]? = b[0]? ∧ a[0]? ≠ b[0]? ∧ a[1]? = b[1]? ∧ a[2]? = b[2]? ∧ a[4]? = b[4]?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavaAndTheMirroredListsOfDistinctions
