import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 63a:5–6. A true flag marks a handful taken with the left hand. A true flag marks the reading that any place in the courtyard is fit. This paragraph names Rabbi Akiva as the one who explains, where the parallel in Menachot names Rabbi Yaakov, so the speaker is not modeled. -/
namespace Talmud.HandfulAnywhereInCourt
open Catalog

def paragraph5 : List String := ["בן", "בתירא", "אומר", "מנין", "שאם", "קמץ", "בשמאל", "שיחזיר", "ויקמוץ", "בימין", "ת\"ל", "משם", "ממקום", "שקמץ", "כבר"]
def paragraph6 : List String := ["איכא", "דאמרי", "הוא", "מותיב", "לה", "והוא", "מפרק", "לה", "איכא", "דאמרי", "א\"ל", "ר'", "עקיבא", "לר'", "ירמיה", "בר", "תחליפא", "אסברא", "לך", "לא", "נצרכא", "אלא", "להכשיר", "כל", "העזרה", "כולה"]

def words : List String := paragraph5 ++ paragraph6
abbrev retake (leftHand : Bool) := leftHand
abbrev fit (anywhere : Bool) := anywhere

def inPassage (p : Person) : Bool :=
  if p = «rav-yirmeyah-b-tahlifa» then decide ((words.drop 29).take 3 = ["ירמיה", "בר", "תחליפא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-yirmeyah-b-tahlifa» = true ∧
     (words.drop 4).take 6 = ["שאם", "קמץ", "בשמאל", "שיחזיר", "ויקמוץ", "בימין"]) ∧
    (retake l = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-yirmeyah-b-tahlifa» = true ∧
     (words.drop 37).take 4 = ["להכשיר", "כל", "העזרה", "כולה"]) ∧
    (fit a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.HandfulAnywhereInCourt
