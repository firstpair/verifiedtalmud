import VerifiedTalmud.Catalog
/-! 64a:8–9. First flag: a fixed amount was named; second: the produce grows by itself. The baraita forbids a fixed amount since it does not yet exist. The flag says the produce grows by itself. Since it grows by itself, it is permitted; the Gemara then challenges him from the baraita. -/
namespace Talmud.MilkAndWoolSoldAhead
open Catalog

def paragraph8 : List String := ["אבל", "אם", "אמר", "לו", "מה", "שעזי", "חולבות", "כך", "וכך", "מכור", "לך", "מה", "שרחלי", "גוזזות", "כך", "וכך", "מכור", "לך", "מה", "שכוורתי", "רודה", "כך", "וכך", "מכור", "לך", "אסור", "ואע\"ג", "דממילא", "קא", "רבו", "כיון", "דליתנהו", "בההיא", "שעתא", "אסור"]
def paragraph9 : List String := ["איכא", "דאמרי", "אמר", "רבא", "כיון", "דממילא", "קא", "רבו", "שפיר", "דמי", "והתניא", "כך", "וכך", "אסור"]

def words : List String := paragraph8 ++ paragraph9
abbrev permittedSale (fixedAmount growsByItself : Bool) : Bool := !fixedAmount || growsByItself
abbrev rabaVersion (growsByItself : Bool) : Bool := growsByItself

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 38).take 1 = ["רבא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 21).take 5 = ["כך", "וכך", "מכור", "לך", "אסור"]) ∧
    (permittedSale true false = false ∧ permittedSale false g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 39).take 6 = ["כיון", "דממילא", "קא", "רבו", "שפיר", "דמי"]) ∧
    (rabaVersion true = true ∧ permittedSale true (rabaVersion true) = true ∧ permittedSale true (rabaVersion false) = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MilkAndWoolSoldAhead
