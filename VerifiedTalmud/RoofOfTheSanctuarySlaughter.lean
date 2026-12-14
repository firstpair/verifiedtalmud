import VerifiedTalmud.Catalog
/-! 107b:14–15. The first flag selects Rava’s reading; the second says whether the place is fit for slaughtering some offering. Ulla makes liability depend on the place being unfit for every offering, and the roof is such a place. On Rava’s reading “to the entrance of the Tent of Meeting” excludes the roof, so no liability follows whatever the fitness of the place; the Gemara then asks what “in the camp” would add on that reading. -/
namespace Talmud.RoofOfTheSanctuarySlaughter
open Catalog

def paragraph14 : List String := ["אמר", "עולא", "השוחט", "על", "גגו", "של", "היכל", "חייב", "הואיל", "ואין", "ראוי", "לשחיטת", "כל", "זבח", "מתקיף", "לה", "רבא", "א\"כ", "ניכתוב", "קרא", "(אל)", "מחוץ", "למחנה", "ולא", "בעי", "אל", "פתח", "אהל", "מועד", "אל", "פתח", "אהל", "מועד", "ל\"ל", "לאו", "למעוטי", "גגו"]
def paragraph15 : List String := ["ולרבא", "א\"כ", "נכתוב", "אל", "פתח", "אהל", "מועד", "במחנה", "(ואל)", "מחוץ", "למחנה", "ל\"ל", "לאו", "לאתויי", "גגו"]

def words : List String := paragraph14 ++ paragraph15
abbrev roofLiable (ravaView fitForAnyOffering : Bool) : Bool := if ravaView then false else !fitForAnyOffering

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 3 = ["אמר", "עולא", "השוחט"]) else
  if p = «rava» then decide ((words.drop 14).take 3 = ["מתקיף", "לה", "רבא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rava» = true ∧
     (words.drop 2).take 12 = ["השוחט", "על", "גגו", "של", "היכל", "חייב", "הואיל", "ואין", "ראוי", "לשחיטת", "כל", "זבח"]) ∧
    (roofLiable false f = !f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rava» = true ∧
     (words.drop 37).take 7 = ["ולרבא", "א\"כ", "נכתוב", "אל", "פתח", "אהל", "מועד"]) ∧
    (roofLiable true f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.RoofOfTheSanctuarySlaughter
