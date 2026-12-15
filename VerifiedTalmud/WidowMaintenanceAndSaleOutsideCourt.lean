import VerifiedTalmud.Catalog
/-! 97a:16–18. Compare the two listed statuses. Use marriage as the marker of maintenance entitlement in this comparison. Vary whether support is required and hold other sale conditions fixed. -/
namespace Talmud.WidowMaintenanceAndSaleOutsideCourt
open Catalog

def paragraph16 : List String := ["מתני׳", "אלמנה", "בין", "מן", "האירוסין", "בין", "מן", "הנשואין", "מוכרת", "שלא", "בבית", "דין"]
def paragraph17 : List String := ["ר'", "שמעון", "אומר", "מן", "הנשואין", "מוכרת", "שלא", "בבית", "דין", "מן", "האירוסין", "לא", "תמכור", "אלא", "בבית", "דין", "מפני", "שאין", "לה", "מזונות", "וכל", "שאין", "לה", "מזונות", "לא", "תמכור", "אלא", "בבית", "דין:"]
def paragraph18 : List String := ["גמ׳", "בשלמא", "מן", "הנשואין", "משום", "מזוני"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev privateSale (married requireSupport : Bool) := married || !requireSupport

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 13).take 1 = ["שמעון"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 1).take 11 = ["אלמנה", "בין", "מן", "האירוסין", "בין", "מן", "הנשואין", "מוכרת", "שלא", "בבית", "דין"] ∧
     (words.drop 21).take 7 = ["מן", "האירוסין", "לא", "תמכור", "אלא", "בבית", "דין"]) ∧
    (privateSale m false ≠ privateSale m true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (r : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 28).take 13 = ["מפני", "שאין", "לה", "מזונות", "וכל", "שאין", "לה", "מזונות", "לא", "תמכור", "אלא", "בבית", "דין:"] ∧
     (words.drop 42).take 5 = ["בשלמא", "מן", "הנשואין", "משום", "מזוני"]) ∧
    (privateSale true r = true ∧ (privateSale false r = true ↔ r = false)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.WidowMaintenanceAndSaleOutsideCourt
