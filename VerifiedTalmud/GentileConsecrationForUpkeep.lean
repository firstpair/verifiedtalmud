import VerifiedTalmud.Catalog
/-! 3a:11–12. The first flag marks a gentile’s offering, the second Rabbi Yosei’s view. Rabbi Yosei (taken to be Rabbi Yosei ben Ḥalafta) would be stringent in all these laws, since “to the Lord” is written of them. The first flag marks property consecrated by gentiles, the second consecration for Temple upkeep. For altar offerings there is no misuse; for Temple upkeep there is, since that is consecrated in its body like teruma. -/
namespace Talmud.GentileConsecrationForUpkeep
open Catalog

def paragraph11 : List String := ["אמר", "ר'", "יוסי", "רואה", "אני", "בכולן", "להחמיר", "מאי", "טעמא", "(ויקרא", "כב,", "יח)", "לה'", "כתיב", "ביה"]
def paragraph12 : List String := ["בד\"א", "בקדשי", "מזבח", "אבל", "בקדשי", "בדק", "הבית", "מועלין", "בהן", "מ\"ט", "דכי", "גמרינן", "מעילה", "חטא", "חטא", "מתרומה", "דומיא", "דתרומה", "דקדוש", "קדושת", "הגוף", "אבל", "בקדושת", "בדק", "הבית", "דקדושת", "דמים", "לא"]

def words : List String := paragraph11 ++ paragraph12
abbrev treatedStrictly (gentileOffering followsYosei : Bool) : Bool := !gentileOffering || followsYosei
abbrev meilah (gentiles forTempleUpkeep : Bool) : Bool := !gentiles || forTempleUpkeep

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 3 = ["אמר", "ר'", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 7 = ["אמר", "ר'", "יוסי", "רואה", "אני", "בכולן", "להחמיר"]) ∧
    (treatedStrictly true true = true ∧ treatedStrictly true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 18).take 6 = ["אבל", "בקדשי", "בדק", "הבית", "מועלין", "בהן"]) ∧
    (meilah true true = true ∧ meilah true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GentileConsecrationForUpkeep
