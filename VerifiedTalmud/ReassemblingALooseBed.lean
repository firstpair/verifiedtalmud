import VerifiedTalmud.Catalog
/-! 47b:1–2. The first flag records that the joint is loose, the second that Rabban Shimon ben Gamliel’s view is followed. The objector holds that a rabbinic prohibition remains; Rava answers that he follows Rabban Shimon ben Gamliel. Rav Ḥama, whose household it was, is not identified in the catalog with certainty and is left out. -/
namespace Talmud.ReassemblingALooseBed
open Catalog

def paragraph1 : List String := ["אבל", "אסור", "ולא", "יתקע", "ואם", "תקע", "חייב", "חטאת", "רשב\"ג", "אומר", "אם", "היה", "רפוי", "מותר"]
def paragraph2 : List String := ["בי", "רב", "חמא", "הוה", "מטה", "גללניתא", "הוה", "מהדרי", "לה", "ביומא", "טבא", "א\"ל", "ההוא", "מדרבנן", "לרבא", "מאי", "דעתיך", "בנין", "מן", "הצד", "הוא", "נהי", "דאיסורא", "דאורייתא", "ליכא", "איסורא", "דרבנן", "מיהא", "איכא", "אמר", "ליה", "אנא", "כרשב\"ג", "סבירא", "לי", "דאמר", "אם", "היה", "רפוי", "מותר:"]

def words : List String := paragraph1 ++ paragraph2
abbrev allowedOnFestival (loose followRSBG : Bool) := loose && followRSBG

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 28).take 1 = ["לרבא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 10).take 4 = ["אם", "היה", "רפוי", "מותר"]) ∧
    (allowedOnFestival l true = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 35).take 8 = ["נהי", "דאיסורא", "דאורייתא", "ליכא", "איסורא", "דרבנן", "מיהא", "איכא"]) ∧
    (allowedOnFestival true true = true ∧ allowedOnFestival true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReassemblingALooseBed
