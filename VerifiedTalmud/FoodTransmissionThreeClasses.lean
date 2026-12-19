import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 14a:9. Both restrictions proposed at 14a:10–11 exclude food-to-food transfer for ordinary food and leave it possible for sacred food. Hold other requirements fixed. Abaye also permits the transfer for teruma. Rav Adda bar Ahava in Rava’s name limits it to sacred food. -/
namespace Talmud.FoodTransmissionThreeClasses
open Catalog

def words : List String := ["והא", "אין", "אוכל", "מטמא", "אוכל", "דתניא", "יכול", "יהא", "אוכל", "מטמא", "אוכל", "ת\"ל", "(ויקרא", "יא,", "לח)", "וכי", "יתן", "מים", "על", "זרע", "ונפל", "מנבלתם", "עליו", "טמא", "הוא", "הוא", "טמא", "ואין", "עושה", "כיוצא", "בו", "טמא"]

def context14ap10 : List String := ["הניחא", "לאביי", "דאמר", "לא", "שנו", "אלא", "בחולין", "אבל", "בתרומה", "וקדשים", "עושה", "כיוצא", "בו"]
def context14ap11 : List String := ["ולרב", "אדא", "בר", "אהבה", "משמיה", "דרבא", "נמי", "דאמר", "לא", "שנו", "אלא", "חולין", "ותרומה", "אבל", "בקדשים", "עושה", "כיוצא", "בהן", "שפיר"]
inductive Class where
  | ordinary | teruma | sacred
  deriving DecidableEq
def transmits (abaye : Bool) : Class → Bool
  | .ordinary => false
  | .teruma => abaye
  | .sacred => true
def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context14ap10.drop 1).take 1 = ["לאביי"]) else
  if p = «rav-adda-bar-ahava-unspecified» then decide ((context14ap11.drop 0).take 4 = ["ולרב", "אדא", "בר", "אהבה"]) else
  if p = «rava» then decide ((context14ap11.drop 4).take 2 = ["משמיה", "דרבא"]) else
  false

theorem textualCase (view : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-adda-bar-ahava-unspecified» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["והא", "אין", "אוכל", "מטמא", "אוכל"] ∧
     (words.drop 25).take 7 = ["הוא", "טמא", "ואין", "עושה", "כיוצא", "בו", "טמא"]) ∧
    (((context14ap11.drop 13).take 5 = ["אבל", "בקדשים", "עושה", "כיוצא", "בהן"]) ∧ (transmits view .ordinary = false ∧ transmits view .sacred = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases view <;> decide

theorem consequence (x : Class) :
    (inPassage «abaye» = true ∧
     inPassage «rav-adda-bar-ahava-unspecified» = true ∧
     inPassage «rava» = true ∧
     (words.drop 27).take 5 = ["ואין", "עושה", "כיוצא", "בו", "טמא"]) ∧
    (((context14ap11.drop 13).take 5 = ["אבל", "בקדשים", "עושה", "כיוצא", "בהן"]) ∧ (transmits true x ≠ transmits false x ↔ x = .teruma)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.FoodTransmissionThreeClasses
