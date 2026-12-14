import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 42b:11–14. He can say: you did not tell me to take from this pile and not from that one. The first flag marks such an explicit ban, the second the taking of the other pile. Rav Sama son of Rava: the beer soured into vinegar. Rav Ashi: the hops were wasted on a bad brew. Either case leaves a loss. -/
namespace Talmud.SouredBeerFromDepositedHops
open Catalog

def paragraph11 : List String := ["נימא", "ליה", "לדידיה", "זיל", "שלים", "אמר", "אנא", "אמרי", "ליה", "מהאי", "רמי"]
def paragraph12 : List String := ["נימא", "ליה", "לסרסיה", "זיל", "שלים", "אמר", "לא", "א\"ל", "מהאי", "רמי", "ומהאי", "לא", "תירמי"]
def paragraph13 : List String := ["ואי", "דשהא", "שיעור", "לאיתויי", "ליה", "ולא", "אייתי", "ליה", "גלי", "אדעתיה", "דניחא", "ליה", "בדלא", "שהא"]
def paragraph14 : List String := ["סוף", "סוף", "מאי", "פסידא", "איכא", "והא", "קא", "משתרשי", "ליה", "א\"ר", "סמא", "בריה", "דרבא", "דהוה", "שיכרא", "חלא", "רב", "אשי", "אמר", "בכיסי"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev brewerLiable (explicitBan tookOther : Bool) := explicitBan && tookOther
abbrev ownerLoses (beerSoured hopsWasted : Bool) := beerSoured || hopsWasted

def inPassage (p : Person) : Bool :=
  if p = «rav-sama-b-rava» then decide ((words.drop 48).take 3 = ["סמא", "בריה", "דרבא"]) else
  if p = «rav-ashi» then decide ((words.drop 54).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-sama-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 21).take 3 = ["ומהאי", "לא", "תירמי"]) ∧
    (brewerLiable false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-sama-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 51).take 3 = ["דהוה", "שיכרא", "חלא"]) ∧
    (ownerLoses true w = true ∧ ownerLoses false false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.SouredBeerFromDepositedHops
