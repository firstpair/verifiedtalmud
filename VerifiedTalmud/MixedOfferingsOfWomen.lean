import VerifiedTalmud.Catalog
/-! 74b:17–18. The flags mark an offering that needs the laying of hands and a woman’s offering. An offering that needs the owner’s hands cannot be offered when the owner is unknown. The mishna speaks of women’s offerings, which need no laying of hands; men’s offerings are not offered so. Rav Yosef is taken as Rav Yosef bar Ḥiyya. -/
namespace Talmud.MixedOfferingsOfWomen
open Catalog

def paragraph17 : List String := ["קדשים", "בקדשים", "מין", "במינו", "כו':", "והא", "בעי", "סמיכה"]
def paragraph18 : List String := ["אמר", "רב", "יוסף", "בקרבן", "נשים", "אבל", "בקרבן", "אנשים", "לא"]

def words : List String := paragraph17 ++ paragraph18
abbrev mixedOk (needsLaying womensOffering : Bool) : Bool := !needsLaying || womensOffering

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 8).take 3 = ["אמר", "רב", "יוסף"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 5).take 3 = ["והא", "בעי", "סמיכה"]) ∧
    (mixedOk true false = false ∧ mixedOk false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (n : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 11).take 6 = ["בקרבן", "נשים", "אבל", "בקרבן", "אנשים", "לא"]) ∧
    (mixedOk n true = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.MixedOfferingsOfWomen
