import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 81a:1. The flag says whether the question is the yavam himself. No: the same applies to anyone else; the mishna spoke of him for symmetry. -/
namespace Talmud.StrayingYevamaDisqualified
open Catalog

def words : List String := ["לימא", "תיהוי", "תיובתא", "דרב", "המנונא", "דאמר", "שומרת", "יבם", "שזינתה", "פסולה", "ליבמה", "לא", "הוא", "הדין", "אפילו", "לאחר", "נמי", "ואיידי", "דתנא", "רישא", "בדידיה", "תנא", "נמי", "סיפא", "בדידיה:"]

abbrev disqualified2422 (toYavam : Bool) : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rav-hamnuna-unspecified-bavli» then decide ((words.drop 3).take 2 = ["דרב", "המנונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-hamnuna-unspecified-bavli» = true ∧
     (words.drop 6).take 5 = ["שומרת", "יבם", "שזינתה", "פסולה", "ליבמה"]) ∧
    (disqualified2422 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-hamnuna-unspecified-bavli» = true ∧
     (words.drop 12).take 5 = ["הוא", "הדין", "אפילו", "לאחר", "נמי"]) ∧
    (disqualified2422 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StrayingYevamaDisqualified
