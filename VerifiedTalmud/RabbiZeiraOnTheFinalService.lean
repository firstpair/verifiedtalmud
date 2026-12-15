import VerifiedTalmud.Catalog
/-! 27b:10–11. The mishna prefers what has no rectification if done at the wrong time; the wood can be rectified. The flags mark a daytime service and one that can be rectified. Rabbi Zeira objects: is there a service followed by another service for which a non-priest incurs death? Liability is for a final service. The flags mark a final service and a non-priest. -/
namespace Talmud.RabbiZeiraOnTheFinalService
open Catalog

def paragraph10 : List String := ["הך", "דלית", "לה", "תקנתא", "קתני", "הך", "דאית", "לה", "תקנתא", "לא", "קתני"]
def paragraph11 : List String := ["וא\"ד", "מתקיף", "לה", "רבי", "זירא", "וכי", "יש", "לך", "עבודה", "שיש", "אחריה", "עבודה", "ופסולה", "בזר"]

def words : List String := paragraph10 ++ paragraph11
abbrev namedInMishna (daytime rectifiable : Bool) : Bool := daytime && !rectifiable
abbrev nonPriestLiable (finalService nonPriest : Bool) : Bool := finalService && nonPriest

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 14).take 2 = ["רבי", "זירא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 0).take 5 = ["הך", "דלית", "לה", "תקנתא", "קתני"]) ∧
    (namedInMishna true false = true ∧ namedInMishna true true = false ∧ namedInMishna false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 16).take 9 = ["וכי", "יש", "לך", "עבודה", "שיש", "אחריה", "עבודה", "ופסולה", "בזר"]) ∧
    (nonPriestLiable false true = false ∧ nonPriestLiable true true = true ∧ nonPriestLiable f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.RabbiZeiraOnTheFinalService
