import VerifiedTalmud.Catalog
/-! 6b:16–18. The first flag marks fitness for the entrance of the Tent of Meeting, the second designation for the Lord. They pass the first test and fail the second. Rava then explains why the same word includes in one verse and excludes in the other. -/
namespace Talmud.DesignatedForTheLord
open Catalog

def paragraph16 : List String := ["ת\"ל", "ואל", "פתח", "אהל", "מועד", "וגו'", "הראוי", "לפתח", "אהל", "מועד", "חייבין", "עליו", "משום", "שוחטי", "חוץ", "שאין", "ראוי", "לפתח", "אהל", "מועד", "אין", "חייבין", "עליו", "משום", "שוחטי", "חוץ"]
def paragraph17 : List String := ["אוציא", "אני", "את", "אלו", "ולא", "אוציא", "פרת", "חטאת", "ושעיר", "המשתלח", "שהן", "ראויין", "לפתח", "אהל", "מועד", "ת\"ל", "לה'", "מי", "שמיוחדין", "לה'", "יצאו", "אלו", "שאין", "מיוחדין", "לה'"]
def paragraph18 : List String := ["אמר", "רבא", "התם", "מעניינא", "דקרא", "ואל", "פתח", "לרבות", "לה'", "להוציא", "הכא", "דאשה", "להוציא", "לה'", "לרבות"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev liable (fit designated : Bool) := fit && designated

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 51).take 3 = ["אמר", "רבא", "התם"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 6).take 9 = ["הראוי", "לפתח", "אהל", "מועד", "חייבין", "עליו", "משום", "שוחטי", "חוץ"]) ∧
    (liable f true = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (d : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 32).take 9 = ["פרת", "חטאת", "ושעיר", "המשתלח", "שהן", "ראויין", "לפתח", "אהל", "מועד"] ∧
     (words.drop 46).take 4 = ["יצאו", "אלו", "שאין", "מיוחדין"]) ∧
    (liable true d = false ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DesignatedForTheLord
