import VerifiedTalmud.Catalog
/-! 27a:3–11. Priesthood. Needs priest. -/
namespace Talmud.PriesthoodFromReceiving
open Catalog

def paragraph3 : List String := ["מכדי", "מקבלה", "ואילך", "מצות", "כהונה", "ונתנו", "בני", "אהרן", "למה", "לי", "למעוטי", "הפשט", "וניתוח"]
def paragraph4 : List String := ["ואכתי", "איצטריך", "סלקא", "דעתך", "אמינא", "כיון", "דלאו", "עבודה", "דמעכבא", "כפרה", "היא", "לא", "תיבעי", "כהונה", "קמ\"ל", "דבעי", "כהונה"]
def paragraph5 : List String := ["אלא", "מהכא", "(ויקרא", "א,", "ח)", "וערכו", "בני", "אהרן", "הכהנים", "את", "הנתחים", "את", "הראש", "ואת", "הפדר", "מכדי", "מקבלה", "ואילך", "מצות", "כהונה", "וערכו", "למה", "לי", "למעוטי", "הפשט", "וניתוח"]
def paragraph6 : List String := ["ואימא", "למעוטי", "סידור", "שני", "גזירי", "עצים", "מסתברא", "דיבחא", "דכותיה", "ממעט"]
def paragraph7 : List String := ["אדרבה", "סדור", "דכותיה", "ממעט"]
def paragraph8 : List String := ["לא", "ס\"ד", "דאמר", "מר", "(ויקרא", "א,", "יג)", "והקריב", "הכהן", "את", "הכל", "המזבחה", "זו", "הולכת", "אברים", "לכבש", "הולכת", "אברים", "לכבש", "הוא", "דבעיא", "כהונה", "הולכת", "עצים", "לא", "בעיא", "כהונה", "הא", "סידור", "שני", "גזירי", "עצים", "בעיא", "כהונה"]
def paragraph9 : List String := ["וערכו", "למה", "לי", "למעוטי", "הפשט", "וניתוח", "ואימא", "הכי", "נמי", "לגופיה"]
def paragraph10 : List String := ["אלא", "והקטיר", "הכהן", "את", "הכל", "למאי", "אתא", "למעוטי", "הפשט", "וניתוח"]
def paragraph11 : List String := ["והקריב", "הכהן", "את", "הכל", "המזבחה", "זו", "הולכת", "אברים", "לכבש", "הולכת", "אברים", "לכבש", "הוא", "דבעיא", "כהונה", "הולכת", "עצים", "לא", "בעיא", "כהונה", "הא", "סדור", "שני", "גזירי", "עצים", "בעיא", "כהונה", "ונתנו", "לגופיה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev priest5488 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["מכדי", "מקבלה", "ואילך", "מצות", "כהונה"]) ∧
    (priest5488 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 27).take 3 = ["קמ\"ל", "דבעי", "כהונה"]) ∧
    (priest5488 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriesthoodFromReceiving
