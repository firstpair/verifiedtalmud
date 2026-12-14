import VerifiedTalmud.Catalog
/-! 10a:8–10. The flags mark a married daughter and the husband’s rights. Once she marries, the husband has more: he eats the produce of her property. The flags mark a girl of three years and a day and betrothal by intercourse. Such a girl is betrothed by it. -/
namespace Talmud.IntercourseAndTheFathersRights
open Catalog

def paragraph8 : List String := ["אמר", "אביי", "ת\"ש", "האב", "זכאי", "בבתו", "בקדושיה", "בכסף", "בשטר", "ובביאה", "וזכאי", "במציאתה", "ובמעשה", "ידיה", "ובהפרת", "נדריה", "ומקבל", "את", "גיטה", "ואינו", "אוכל", "פירות", "בחייה", "נישאת", "יתר", "עליו", "הבעל", "שאוכל", "פירות", "בחייה"]
def paragraph9 : List String := ["קתני", "ביאה", "וקתני", "נישאת", "כי", "קתני", "נישאת", "אשארא"]
def paragraph10 : List String := ["אמר", "רבא", "תא", "שמע", "בת", "שלש", "שנים", "ויום", "אחד", "מתקדשת", "בביאה", "ואם", "בא", "עליה", "יבם", "קנאה", "וחייבין", "עליה", "משום", "אשת", "איש", "ומטמאה", "את", "בועלה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev husbandEats (married husband : Bool) := married && husband
abbrev betrothed (threeYearsAndDay intercourse : Bool) := threeYearsAndDay && intercourse

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((words.drop 38).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 23).take 7 = ["נישאת", "יתר", "עליו", "הבעל", "שאוכל", "פירות", "בחייה"]) ∧
    (husbandEats true true = true ∧ husbandEats false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (i : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 42).take 7 = ["בת", "שלש", "שנים", "ויום", "אחד", "מתקדשת", "בביאה"]) ∧
    (betrothed true true = true ∧ betrothed false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.IntercourseAndTheFathersRights
