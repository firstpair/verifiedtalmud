import VerifiedTalmud.Catalog
/-! 22b:16. Compare just the verbs in the two citations adduced by the school of Rabbi Yishmael. Normalize the return to an arrival in the cited house inspection. No general equivalence of synonyms is assumed. -/
namespace Talmud.ReturnAndArrivalAtTheHouse
open Catalog

def words : List String := ["מאי", "נפקא", "מינה", "הא", "תנא", "דבי", "רבי", "ישמעאל", "(ויקרא", "יד:לט)", "ושב", "הכהן", "(ויקרא", "יד,", "מד)", "ובא", "הכהן", "זו", "היא", "שיבה", "זו", "היא", "ביאה"]

abbrev visitMeaning (verb : String) := if verb = "ושב" then "ובא" else verb

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 6).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 4).take 4 = ["תנא", "דבי", "רבי", "ישמעאל"] ∧
     (words.drop 10).take 2 = ["ושב", "הכהן"] ∧
     (words.drop 15).take 2 = ["ובא", "הכהן"]) ∧
    (("ושב" : String) ≠ "ובא") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 17).take 6 = ["זו", "היא", "שיבה", "זו", "היא", "ביאה"]) ∧
    (visitMeaning "ושב" = visitMeaning "ובא" ∧ visitMeaning "ושב" ≠ visitMeaning "הלך") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReturnAndArrivalAtTheHouse
