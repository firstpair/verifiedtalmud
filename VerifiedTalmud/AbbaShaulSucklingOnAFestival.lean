import VerifiedTalmud.Catalog
/-! 114a:11–12. When there was pain but no danger: with danger even Shabbat is permitted, with neither even a Festival is forbidden. The flags mark a Festival and pain. Sucking is extracting in an unusual manner; the Sages decreed against it on Shabbat, whose prohibition carries stoning, but not on a Festival, whose prohibition is a plain negative commandment. -/
namespace Talmud.AbbaShaulSucklingOnAFestival
open Catalog

def paragraph11 : List String := ["אבא", "שאול", "אומר", "נוהגין", "היינו", "שיונקים", "מבהמה", "טהורה", "ביום", "טוב:", "היכי", "דמי", "אי", "דאיכא", "סכנה", "אפילו", "בשבת", "נמי", "ואי", "דליכא", "סכנה", "אפילו", "ביום", "טוב", "אסור", "לא", "צריכא", "דאיכא", "צערא"]
def paragraph12 : List String := ["וקסבר", "מפרק", "כלאחר", "יד", "הוא", "שבת", "דאיסור", "סקילה", "גזרו", "רבנן", "יו\"ט", "דאיסור", "לאו", "לא", "גזרו", "ביה", "רבנן"]

def words : List String := paragraph11 ++ paragraph12
abbrev permittedSuckle (festival pain : Bool) : Bool := festival && pain
abbrev decreed (stoningOffense unusualManner : Bool) : Bool := stoningOffense && unusualManner

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 0).take 3 = ["אבא", "שאול", "אומר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «abba-shaul» = true ∧
     (words.drop 25).take 4 = ["לא", "צריכא", "דאיכא", "צערא"]) ∧
    (permittedSuckle true true = true ∧ permittedSuckle false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (u : Bool) :
    (inPassage «abba-shaul» = true ∧
     (words.drop 34).take 5 = ["שבת", "דאיסור", "סקילה", "גזרו", "רבנן"]) ∧
    (decreed true true = true ∧ decreed false u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.AbbaShaulSucklingOnAFestival
