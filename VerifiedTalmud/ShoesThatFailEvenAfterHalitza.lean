import VerifiedTalmud.Catalog
/-! 104a:1. Rava’s ruling starts on 103b:19. The pair records permission beforehand and validity afterward for a condemned city’s sandal and an elder’s burial sandal. Restrict Rava’s list to the sandal used in worship, one offered in worship, and the two additions on 104a. Only the first of these four retains validity. -/
namespace Talmud.ShoesThatFailEvenAfterHalitza
open Catalog

def words : List String := ["ושל", "עיר", "הנדחת", "ושל", "זקן", "העשוי", "לכבודו", "לא", "תחלוץ", "ואם", "חלצה", "חליצתה", "פסולה"]

def context103bp19 : List String := ["אמר", "רבא", "הלכתא", "אחד", "סנדל", "המוסגר", "ואחד", "סנדל", "שמוחלט", "ואחד", "סנדל", "של", "עבודת", "כוכבים", "לא", "תחלוץ", "ואם", "חלצה", "חליצתה", "כשרה", "של", "תקרובת", "עבודת", "כוכבים"]
inductive Shoe1760 where | idol | offering | condemnedCity | burial deriving DecidableEq
abbrev ruling1760 (s : Shoe1760) := (false, decide (s = .idol))
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context103bp19.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 3 = ["ושל", "עיר", "הנדחת"] ∧
     (words.drop 3).take 4 = ["ושל", "זקן", "העשוי", "לכבודו"] ∧
     (words.drop 11).take 2 = ["חליצתה", "פסולה"]) ∧
    (ruling1760 .condemnedCity = (false,false) ∧ ruling1760 .burial = (false,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Shoe1760) :
    (inPassage «rava» = true ∧
     (words.drop 7).take 6 = ["לא", "תחלוץ", "ואם", "חלצה", "חליצתה", "פסולה"]) ∧
    ((ruling1760 s).1 = false ∧ ((ruling1760 s).2 = true ↔ s = .idol)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ShoesThatFailEvenAfterHalitza
