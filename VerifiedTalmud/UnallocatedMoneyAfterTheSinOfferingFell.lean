import VerifiedTalmud.Catalog
/-! 26a:6. Unallocated money falls to communal gift offerings, as long as all the money is mixed together. Rava says that if the money for the sin-offering separated from the rest, all of it counts as allocated and no longer goes to gift offerings. The flag marks unallocated money. -/
namespace Talmud.UnallocatedMoneyAfterTheSinOfferingFell
open Catalog

def words : List String := ["אמר", "רבא", "הא", "דאמרן", "מעות", "סתומין", "יפלו", "לנדבה", "אם", "נפלה", "דמי", "חטאת", "מביניהן", "הרי", "הן", "כמפורשין"]

abbrev toGift (unallocated sinMoneyFell : Bool) : Bool := unallocated && !sinMoneyFell

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 4).take 4 = ["מעות", "סתומין", "יפלו", "לנדבה"]) ∧
    (toGift true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 8).take 8 = ["אם", "נפלה", "דמי", "חטאת", "מביניהן", "הרי", "הן", "כמפורשין"]) ∧
    (toGift u true = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.UnallocatedMoneyAfterTheSinOfferingFell
