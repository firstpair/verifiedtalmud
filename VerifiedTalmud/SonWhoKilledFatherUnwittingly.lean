import VerifiedTalmud.Catalog
/-! 8b:12–14. Flags: the father-killer’s penalty is strangling, and strangling is graver than the sword. Rabbi Shimon holds both, so the unwitting act is not atoned by exile; the Rabbis make the penalty the sword, whose unwitting form exile atones. Rava reads the exclusion as a wound, not a killing: though intentional wounding of a father is capital, the unwitting wound brings no exile. The first flag marks a death caused, the second a wound alone. -/
namespace Talmud.SonWhoKilledFatherUnwittingly
open Catalog

def paragraph12 : List String := ["לר\"ש", "דאמר", "חנק", "חמור", "מסייף", "שגגת", "סייף", "ניתנה", "לכפרה", "שגגת", "חנק", "לא", "ניתנה", "לכפרה"]
def paragraph13 : List String := ["לרבנן", "דאמרי", "סייף", "חמור", "מחנק", "הורג", "אביו", "[בשוגג]", "שגגת", "סייף", "הוא", "ושגגת", "סייף", "ניתנה", "לכפרה"]
def paragraph14 : List String := ["רבא", "אמר", "פרט", "לעושה", "חבורה", "באביו", "בשוגג", "ס\"ד", "אמינא", "כיון", "דבמזיד", "בר", "קטלא", "הוא", "בשוגג", "נמי", "ליגלי", "קמ\"ל:"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev exileAtones (penaltyIsStrangling strangleGraver : Bool) := !(penaltyIsStrangling && strangleGraver)
abbrev exiled (causedDeath woundOnly : Bool) := causedDeath && !woundOnly

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 29).take 1 = ["רבא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 9).take 5 = ["שגגת", "חנק", "לא", "ניתנה", "לכפרה"]) ∧
    (exileAtones true g = !g ∧ exileAtones false g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (d : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 31).take 5 = ["פרט", "לעושה", "חבורה", "באביו", "בשוגג"]) ∧
    (exiled d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SonWhoKilledFatherUnwittingly
