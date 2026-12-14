import VerifiedTalmud.Catalog
/-! 65b:2–3. The first flag marks an item fixed in place, the second Rabbi Meir’s view. Rabbi Meir holds that one who sells a vineyard sells its implements, fixed or not. The key is compared to the door, which is fixed, so the mishna distinguishes fixed from unfixed items and does not follow Rabbi Meir. -/
namespace Talmud.KeyLikeTheDoorNotLikeMeir
open Catalog

def paragraph2 : List String := ["גמ׳", "לימא", "מתניתין", "דלא", "כר'", "מאיר", "דאי", "ר\"מ", "הא", "אמר", "מכר", "את", "הכרם", "מכר", "תשמישי", "כרם"]
def paragraph3 : List String := ["אפילו", "תימא", "ר\"מ", "התם", "קביע", "הכא", "לא", "קביע", "והא", "מפתח", "דומיא", "דדלת", "קתני", "מה", "דלת", "דקביעא", "אף", "מפתח", "דקביע", "אלא", "מחוורתא", "מתני'", "דלא", "כר\"מ"]

def words : List String := paragraph2 ++ paragraph3
abbrev includedInSale (fixed meirView : Bool) := fixed || meirView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 4).take 3 = ["כר'", "מאיר", "דאי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 10).take 6 = ["מכר", "את", "הכרם", "מכר", "תשמישי", "כרם"]) ∧
    (includedInSale false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 35).take 5 = ["אלא", "מחוורתא", "מתני'", "דלא", "כר\"מ"]) ∧
    (includedInSale false false = false ∧ includedInSale true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KeyLikeTheDoorNotLikeMeir
