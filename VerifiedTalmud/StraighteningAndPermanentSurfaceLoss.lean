import VerifiedTalmud.Catalog
/-! 15b:12–13. Model the challenge to the cited teaching about the three materials. Assume bending and peeling exhaust the changes in question. The reply identifies permanent peeling. Thus this example cannot isolate the effect of bending alone. -/
namespace Talmud.StraighteningAndPermanentSurfaceLoss
open Catalog

def paragraph12 : List String := ["ת\"ש", "רבי", "אלעזר", "אומר", "עץ", "ארז", "ואזוב", "ושני", "תולעת", "שהפשיל", "בהן", "קופתו", "לאחוריו", "פסולין", "והא", "התם", "הדרי", "ומפשטי"]
def paragraph13 : List String := ["התם", "דאיקלוף", "איקלופי"]

def words : List String := paragraph12 ++ paragraph13
abbrev restored (straight peeled : Bool) := straight && !peeled

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 1).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 4).take 5 = ["עץ", "ארז", "ואזוב", "ושני", "תולעת"] ∧
     (words.drop 14).take 4 = ["והא", "התם", "הדרי", "ומפשטי"]) ∧
    (restored s false = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 18).take 3 = ["התם", "דאיקלוף", "איקלופי"]) ∧
    (restored s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.StraighteningAndPermanentSurfaceLoss
