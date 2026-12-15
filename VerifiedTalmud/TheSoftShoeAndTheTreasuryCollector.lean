import VerifiedTalmud.Catalog
/-! 102b:16–17. Compare the cloth slipper with ordinary shoes and sandals for the proposed classification. This is the inference being tested. Enumerate only the garments in the supporting citation. A collector-specific exclusion need not imply ordinary shoe status. -/
namespace Talmud.TheSoftShoeAndTheTreasuryCollector
open Catalog

def paragraph16 : List String := ["באנפיליא", "חליצתה", "פסולה", "כו':", "למימרא", "דאנפיליא", "לאו", "מנעל", "הוא"]
def paragraph17 : List String := ["ותנן", "נמי", "אין", "התורם", "נכנס", "לא", "בפרגוד", "חפות", "ולא", "באנפיליא", "ואין", "צריך", "לומר", "במנעל", "וסנדל", "לפי", "שאין", "נכנסין", "במנעל", "וסנדל", "לעזרה"]

def words : List String := paragraph16 ++ paragraph17
inductive Wear where | cloth | shoe | sandal | cuffed deriving DecidableEq
open Wear
abbrev footwear (w : Wear) := w = shoe ∨ w = sandal
abbrev collectorBar (w : Wear) := footwear w ∨ w = cloth ∨ w = cuffed

theorem textualCase  :
    ((words.drop 0).take 3 = ["באנפיליא", "חליצתה", "פסולה"] ∧
     (words.drop 4).take 5 = ["למימרא", "דאנפיליא", "לאו", "מנעל", "הוא"]) ∧
    (¬ footwear cloth ∧ footwear shoe ∧ footwear sandal) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Wear) :
    ((words.drop 11).take 8 = ["אין", "התורם", "נכנס", "לא", "בפרגוד", "חפות", "ולא", "באנפיליא"] ∧
     (words.drop 19).take 5 = ["ואין", "צריך", "לומר", "במנעל", "וסנדל"]) ∧
    ((collectorBar w ∧ ¬ footwear w) ↔ w = cloth ∨ w = cuffed) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TheSoftShoeAndTheTreasuryCollector
