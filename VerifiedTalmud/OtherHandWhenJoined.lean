import VerifiedTalmud.Catalog
/-! 24a:7. The first flag marks teruma, the second hands in contact. The other hand becomes impure only when the two are joined. For teruma, when the hands touch, the impurity of one hand passes to the other. -/
namespace Talmud.OtherHandWhenJoined
open Catalog

def words : List String := ["ובתרומה", "אם", "נטמאת", "כו':", "אמר", "רב", "שיזבי", "בחיבורין", "שנו", "אבל", "שלא", "בחיבורין", "לא"]

abbrev otherHandImpure (teruma connected : Bool) : Bool := teruma && connected

def inPassage (p : Person) : Bool :=
  if p = «rav-sheizvi» then decide ((words.drop 6).take 1 = ["שיזבי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-sheizvi» = true ∧
     (words.drop 7).take 6 = ["בחיבורין", "שנו", "אבל", "שלא", "בחיבורין", "לא"]) ∧
    (otherHandImpure t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rav-sheizvi» = true ∧
     (words.drop 0).take 3 = ["ובתרומה", "אם", "נטמאת"]) ∧
    (otherHandImpure true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OtherHandWhenJoined
