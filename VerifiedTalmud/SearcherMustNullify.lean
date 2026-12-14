import VerifiedTalmud.Catalog
/-! 6b:12–14. He must still nullify it. The first flag says he searched, the second that leaven may remain undetected; the obligation follows the second. The Gemara then rejects crumbs as the reason. When the owner cares about them, taking them is robbery; when he does not, they are ownerless even in a guarded field. The first flag says the owner cares, the second that someone took them. -/
namespace Talmud.SearcherMustNullify
open Catalog

def paragraph12 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "הבודק", "צריך", "שיבטל", "מאי", "טעמא", "אי", "נימא", "משום", "פירורין", "הא", "לא", "חשיבי"]
def paragraph13 : List String := ["וכי", "תימא", "כיון", "דמינטר", "להו", "אגב", "ביתיה", "חשיבי", "והתניא", "סופי", "תאנים", "ומשמר", "שדהו", "מפני", "ענבים", "סופי", "ענבים", "ומשמר", "שדהו", "מפני", "מקשאות", "ומפני", "מדלעות"]
def paragraph14 : List String := ["בזמן", "שבעל", "הבית", "מקפיד", "עליהן", "אסורין", "משום", "גזל", "וחייבין", "במעשר", "בזמן", "שאין", "בעל", "הבית", "מקפיד", "עליהן", "מותרין", "משום", "גזל", "ופטורין", "משום", "מעשר"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev mustNullify (searched loafMayRemain : Bool) : Bool := loafMayRemain
abbrev theft (ownerCares taken : Bool) : Bool := ownerCares && taken

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 5 = ["אמר", "רב", "יהודה", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 2).take 4 = ["יהודה", "אמר", "רב", "הבודק"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 3 = ["הבודק", "צריך", "שיבטל"]) ∧
    (mustNullify s true = true ∧ mustNullify true false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 40).take 8 = ["בזמן", "שבעל", "הבית", "מקפיד", "עליהן", "אסורין", "משום", "גזל"]) ∧
    (theft true true = true ∧ theft false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SearcherMustNullify
