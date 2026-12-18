import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 17a:2–3. Two obstacles: the leaven in the dough and subjugation to the kingdoms; either one prevents it. He is dust while alive, so all the more in death; the first flag marks being alive. -/
namespace Talmud.PrayersAfterTheAmidah
open Catalog

def paragraph2 : List String := ["ר'", "אלכסנדרי", "בתר", "צלותיה", "אמר", "הכי", "יהי", "רצון", "מלפניך", "ה'", "אלהינו", "שתעמידנו", "בקרן", "אורה", "ואל", "תעמידנו", "בקרן", "חשכה", "ואל", "ידוה", "לבנו", "ואל", "יחשכו", "עינינו", "איכא", "דאמרי", "הא", "רב", "המנונא", "מצלי", "לה", "ור'", "אלכסנדרי", "בתר", "דמצלי", "אמר", "הכי", "רבון", "העולמים", "גלוי", "וידוע", "לפניך", "שרצוננו", "לעשות", "רצונך", "ומי", "מעכב", "שאור", "שבעיסה", "ושעבוד", "מלכיות", "יהי", "רצון", "מלפניך", "שתצילנו", "מידם", "ונשוב", "לעשות", "חוקי", "רצונך", "בלבב", "שלם."]
def paragraph3 : List String := ["רבא", "בתר", "צלותיה", "אמר", "הכי", "אלהי", "עד", "שלא", "נוצרתי", "איני", "כדאי", "ועכשיו", "שנוצרתי", "כאלו", "לא", "נוצרתי", "עפר", "אני", "בחיי", "ק\"ו", "במיתתי", "הרי", "אני", "לפניך", "ככלי", "מלא", "בושה", "וכלימה", "יהי", "רצון", "מלפניך", "ה'", "אלהי", "שלא", "אחטא", "עוד", "ומה", "שחטאתי", "לפניך", "מרק", "ברחמיך", "הרבים", "אבל", "לא", "ע\"י", "יסורין", "וחלאים", "רעים", "והיינו", "וידוי", "דרב", "המנונא", "זוטי", "ביומא", "דכפורי."]

def words : List String := paragraph2 ++ paragraph3
abbrev freeToObey (leaven subjugation : Bool) := !leaven && !subjugation
abbrev isDust (alive dustInLife : Bool) := dustInLife || !alive

def inPassage (p : Person) : Bool :=
  if p = «rabbi-alexandri» then decide ((words.drop 1).take 3 = ["אלכסנדרי", "בתר", "צלותיה"]) else
  if p = «rava» then decide ((words.drop 62).take 3 = ["רבא", "בתר", "צלותיה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-hamnuna-unspecified-bavli» then decide ((paragraph2.drop 27).take 2 = ["רב", "המנונא"]) else
  if p = «rav-hamnuna-zuti» then decide ((paragraph3.drop 50).take 3 = ["דרב", "המנונא", "זוטי"]) else
  false

theorem textualCase (s l : Bool) :
    (participant «rav-hamnuna-unspecified-bavli» = true ∧
     participant «rav-hamnuna-zuti» = true) ∧
    ((inPassage «rabbi-alexandri» = true ∧
     inPassage «rava» = true ∧
     (words.drop 45).take 6 = ["ומי", "מעכב", "שאור", "שבעיסה", "ושעבוד", "מלכיות"]) ∧
    (freeToObey true s = false ∧ freeToObey l true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> cases l <;> decide

theorem consequence (a : Bool) :
    (participant «rav-hamnuna-unspecified-bavli» = true ∧
     participant «rav-hamnuna-zuti» = true) ∧
    ((inPassage «rabbi-alexandri» = true ∧
     inPassage «rava» = true ∧
     (words.drop 78).take 3 = ["עפר", "אני", "בחיי"]) ∧
    (isDust a true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.PrayersAfterTheAmidah
