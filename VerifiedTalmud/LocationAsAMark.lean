import VerifiedTalmud.Catalog
/-! 22b:14. The flags mark treating the location as a mark and bundles with no other mark. Rabbah says the location is not a mark, so the finder keeps them. The flags mark a secluded area and Rava’s view that the location is a mark. The finder announces the place, and the owner identifies it. -/
namespace Talmud.LocationAsAMark
open Catalog

def words : List String := ["אמר", "לך", "רבא", "לעולם", "דלית", "בהו", "סימן", "ודקא", "אמרת", "ברה\"י", "מאי", "מכריז", "מכריז", "מקום", "ורבה", "אמר", "מקום", "לא", "הוי", "סימן", "דאיתמר", "מקום", "רבה", "אמר", "לא", "הוי", "סימן", "ורבא", "אמר", "הוי", "סימן"]

abbrev mayKeep (placeIsMark noOtherMark : Bool) := !placeIsMark && noOtherMark
abbrev proclaims (secludedArea placeIsMark : Bool) := secludedArea && placeIsMark

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "לך", "רבא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 14).take 2 = ["ורבה", "אמר"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 21).take 6 = ["מקום", "רבה", "אמר", "לא", "הוי", "סימן"]) ∧
    (mayKeep false true = true ∧ mayKeep true n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 12).take 2 = ["מכריז", "מקום"]) ∧
    (proclaims true true = true ∧ proclaims s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LocationAsAMark
