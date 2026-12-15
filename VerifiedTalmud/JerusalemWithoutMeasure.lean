import VerifiedTalmud.Catalog
/-! 75b:7–8. The first flag says the city is Jerusalem, the second that the ministering angels objected. God wished to give Jerusalem a measure; once the angels objected, it was given none. The angels argued that the cities of the nations have no set length and breadth, so Jerusalem should have none either. After their objection Jerusalem is not measured. -/
namespace Talmud.JerusalemWithoutMeasure
open Catalog

def paragraph7 : List String := ["אמר", "רבי", "חנינא", "בר", "פפא", "בקש", "הקדוש", "ברוך", "הוא", "לתת", "את", "ירושלים", "במדה", "שנאמר", "(זכריה", "ב,", "ו)", "ואומר", "אנה", "אתה", "הולך", "ויאמר", "אלי", "למוד", "את", "ירושלים", "לראות", "כמה", "רחבה", "וכמה", "ארכה"]
def paragraph8 : List String := ["אמרו", "מלאכי", "השרת", "לפני", "הקדוש", "ברוך", "הוא", "רבש\"ע", "הרבה", "כרכים", "בראת", "בעולמך", "של", "אומות", "העולם", "ולא", "נתת", "מדת", "ארכן", "ומדת", "רחבן", "ירושלים", "ששמך", "בתוכה", "ומקדשך", "בתוכה", "וצדיקים", "בתוכה", "אתה", "נותן", "בה", "מדה", "מיד", "(זכריה", "ב,", "ח)", "ויאמר", "אליו", "רוץ", "דבר", "אל", "הנער", "הלז", "לאמר", "פרזות", "תשב", "ירושלם", "מרוב", "אדם", "ובהמה", "בתוכה"]

def words : List String := paragraph7 ++ paragraph8
abbrev measured (jerusalem angelsObject : Bool) : Bool := jerusalem && !angelsObject

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-pappa» then decide ((words.drop 1).take 4 = ["רבי", "חנינא", "בר", "פפא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-hanina-b-pappa» = true ∧
     (words.drop 5).take 8 = ["בקש", "הקדוש", "ברוך", "הוא", "לתת", "את", "ירושלים", "במדה"]) ∧
    (measured true a = !a ∧ measured false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-hanina-b-pappa» = true ∧
     (words.drop 39).take 13 = ["הרבה", "כרכים", "בראת", "בעולמך", "של", "אומות", "העולם", "ולא", "נתת", "מדת", "ארכן", "ומדת", "רחבן"]) ∧
    (measured true true = false ∧ measured true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JerusalemWithoutMeasure
