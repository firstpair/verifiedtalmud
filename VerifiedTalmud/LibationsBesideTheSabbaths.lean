import VerifiedTalmud.Catalog
/-! 14a:16–17. The flags mark a festival following Shabbat and libations still owed for the Shabbat offerings. They may be brought on the festival. The flags mark the verse “beside the Sabbaths”, the verse “their meal offerings and their libations”, and a night-time offering. The first verse allows the day after; the second the night. -/
namespace Talmud.LibationsBesideTheSabbaths
open Catalog

def paragraph16 : List String := ["ר\"ל", "אמר", "מהכא", "(ויקרא", "כג,", "לח)", "מלבד", "שבתות", "ה'"]
def paragraph17 : List String := ["וצריכא", "דאי", "כתב", "רחמנא", "מלבד", "שבתות", "ה'", "הוה", "אמינא", "ביום", "אין", "ובלילה", "לא", "אמר", "קרא", "ומנחתם", "ונסכיהם", "ואי", "כתב", "רחמנא", "מנחתם", "ונסכיהם", "ולא", "כתב", "מלבד", "שבתות", "ה'", "הוה", "אמינא", "בלילה", "אין", "ביממא", "לא"]

def words : List String := paragraph16 ++ paragraph17
abbrev bringOnFestival (festivalAfterShabbat libationsPending : Bool) : Bool := festivalAfterShabbat && libationsPending
abbrev allowedTime (shabbatotVerse libationVerse atNight : Bool) : Bool := if atNight then libationVerse else shabbatotVerse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 3 = ["ר\"ל", "אמר", "מהכא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 6).take 3 = ["מלבד", "שבתות", "ה'"]) ∧
    (bringOnFestival true true = true ∧ bringOnFestival false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (l s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 16).take 6 = ["הוה", "אמינא", "ביום", "אין", "ובלילה", "לא"]) ∧
    (allowedTime true l false = true ∧ allowedTime s true true = true ∧ allowedTime true false true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

end Talmud.LibationsBesideTheSabbaths
