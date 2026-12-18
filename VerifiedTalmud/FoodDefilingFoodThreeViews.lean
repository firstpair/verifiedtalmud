import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 14a:10–12. Kind 0 is non-sacred food, 1 is teruma and 2 is sacrificial food. View 1 is Abaye’s. View 2 is the version in Rava’s name that limits the rule to non-sacred food and teruma. View 3 is the other version in his name, under which food never makes food like itself. -/
namespace Talmud.FoodDefilingFoodThreeViews
open Catalog

def paragraph10 : List String := ["הניחא", "לאביי", "דאמר", "לא", "שנו", "אלא", "בחולין", "אבל", "בתרומה", "וקדשים", "עושה", "כיוצא", "בו"]
def paragraph11 : List String := ["ולרב", "אדא", "בר", "אהבה", "משמיה", "דרבא", "נמי", "דאמר", "לא", "שנו", "אלא", "חולין", "ותרומה", "אבל", "בקדשים", "עושה", "כיוצא", "בהן", "שפיר"]
def paragraph12 : List String := ["אלא", "לרבינא", "משמיה", "דרבא", "דאמר", "מקרא", "מלא", "דיבר", "הכתוב", "לא", "שנא", "חולין", "לא", "שנא", "תרומה", "לא", "שנא", "קדשים", "אינו", "עושה", "כיוצא", "בו", "מאי", "איכא", "למימר"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev makesLike (view kind : Nat) : Bool := (view == 1 && kind != 0) || (view == 2 && kind == 2)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["הניחא", "לאביי"]) else
  if p = «rava» then decide ((words.drop 17).take 3 = ["משמיה", "דרבא", "נמי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-adda-bar-ahava-unspecified» then decide ((paragraph11.drop 0).take 4 = ["ולרב", "אדא", "בר", "אהבה"]) else
  if p = «ravina-unspecified» then decide ((paragraph12.drop 0).take 2 = ["אלא", "לרבינא"]) else
  false

theorem textualCase  :
    (participant «rav-adda-bar-ahava-unspecified» = true ∧
     participant «ravina-unspecified» = true) ∧
    ((inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 3).take 10 = ["לא", "שנו", "אלא", "בחולין", "אבל", "בתרומה", "וקדשים", "עושה", "כיוצא", "בו"]) ∧
    (makesLike 1 0 = false ∧ makesLike 1 1 = true ∧ makesLike 1 2 = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «rav-adda-bar-ahava-unspecified» = true ∧
     participant «ravina-unspecified» = true) ∧
    ((inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 41).take 13 = ["לא", "שנא", "חולין", "לא", "שנא", "תרומה", "לא", "שנא", "קדשים", "אינו", "עושה", "כיוצא", "בו"]) ∧
    (makesLike 2 1 = false ∧ makesLike 2 2 = true ∧ makesLike 3 0 = false ∧ makesLike 3 1 = false ∧ makesLike 3 2 = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FoodDefilingFoodThreeViews
