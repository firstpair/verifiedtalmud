import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 8b:11–12. A true flag marks the right hand. The left-hand handful is returned and taken again. The second flag marks a requirement of the north side. The explanation given to Rabbi Yirmeya bar Taḥlifa rejects it for the meal offering. -/
namespace Talmud.LeftHandfulRetaken
open Catalog

def paragraph11 : List String := ["בן", "בתירא", "אומר", "מנין", "שאם", "קמץ", "בשמאל", "שיחזיר", "ויקמוץ", "בימין", "ת\"ל", "וקמץ", "משם", "ממקום", "שקמץ", "כבר"]
def paragraph12 : List String := ["איכא", "דאמרי", "הוא", "מותיב", "לה", "והוא", "מפרק", "לה", "איכא", "דאמרי", "א\"ל", "ר'", "יעקב", "לר'", "ירמיה", "בר", "תחליפא", "אסברא", "לך", "לא", "נצרכא", "אלא", "להכשיר", "את", "כל", "עזרה", "כולה", "שלא", "תאמר", "הואיל", "ועולה", "קדשי", "קדשים", "ומנחה", "קדשי", "קדשים", "מה", "עולה", "טעונה", "צפון", "אף", "מנחה", "טעונה", "צפון"]

def words : List String := paragraph11 ++ paragraph12
abbrev valid (rightHand : Bool) := rightHand
abbrev fit (north needNorth : Bool) := north || !needNorth

def inPassage (p : Person) : Bool :=
  if p = «rav-yirmeyah-b-tahlifa» then decide ((words.drop 30).take 3 = ["ירמיה", "בר", "תחליפא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «yaakov-handful-courtyard» then decide ((paragraph12.drop 11).take 2 = ["ר'", "יעקב"]) else
  false

theorem textualCase  :
    (participant «yaakov-handful-courtyard» = true) ∧
    ((inPassage «rav-yirmeyah-b-tahlifa» = true ∧
     (words.drop 4).take 6 = ["שאם", "קמץ", "בשמאל", "שיחזיר", "ויקמוץ", "בימין"]) ∧
    (valid false = false ∧ valid true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    (participant «yaakov-handful-courtyard» = true) ∧
    ((inPassage «rav-yirmeyah-b-tahlifa» = true ∧
     (words.drop 52).take 8 = ["מה", "עולה", "טעונה", "צפון", "אף", "מנחה", "טעונה", "צפון"]) ∧
    (fit n false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.LeftHandfulRetaken
