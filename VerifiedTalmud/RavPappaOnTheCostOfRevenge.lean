import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 102b:16. Ravina reads it as exclusion from the divine presence for falsehood. The model tracks continued admission. The avenger destroys his own house. In this instance the spirit loses its former place by offering to lie. -/
namespace Talmud.RavPappaOnTheCostOfRevenge
open Catalog

def words : List String := ["מאי", "צא", "אמר", "רבינא", "צא", "ממחיצתי", "שכן", "כתיב", "(תהלים", "קא,", "ז)", "דובר", "שקרים", "לא", "יכון", "לנגד", "עיני", "אמר", "רב", "פפא", "היינו", "דאמרי", "אינשי", "דפרע", "קיניה", "מחריב", "ביתיה"]

abbrev remains (admitted speaksFalsehood : Bool) := admitted && !speaksFalsehood

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 18).take 2 = ["רב", "פפא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((words.drop 3).take 1 = ["רבינא"]) else
  false

theorem textualCase (a : Bool) :
    (participant «ravina-unspecified» = true) ∧
    ((inPassage «rav-pappa» = true ∧
     (words.drop 4).take 2 = ["צא", "ממחיצתי"] ∧
     (words.drop 11).take 6 = ["דובר", "שקרים", "לא", "יכון", "לנגד", "עיני"]) ∧
    (remains a true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (participant «ravina-unspecified» = true) ∧
    ((inPassage «rav-pappa» = true ∧
     (words.drop 17).take 10 = ["אמר", "רב", "פפא", "היינו", "דאמרי", "אינשי", "דפרע", "קיניה", "מחריב", "ביתיה"]) ∧
    (remains true false = true ∧ remains true true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavPappaOnTheCostOfRevenge
