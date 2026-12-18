import VerifiedTalmud.Catalog
/-! 79b:6–7. The flag says whether her basket is in his domain. Buyer’s vessel in seller’s domain. -/
namespace Talmud.BasketWithinHisBasket
open Catalog

def paragraph6 : List String := ["מאי", "טעמא", "דהא", "לא", "נח"]
def paragraph7 : List String := ["וכי", "נח", "מאי", "הוי", "כליו", "של", "לוקח", "ברשות", "מוכר", "הוא"]

def words : List String := paragraph6 ++ paragraph7
abbrev acquires3205 (inHisDomain : Bool) : Bool := !inHisDomain

theorem textualCase  :
    ((words.drop 0).take 5 = ["מאי", "טעמא", "דהא", "לא", "נח"]) ∧
    (acquires3205 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 6 = ["כליו", "של", "לוקח", "ברשות", "מוכר", "הוא"]) ∧
    (acquires3205 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BasketWithinHisBasket
