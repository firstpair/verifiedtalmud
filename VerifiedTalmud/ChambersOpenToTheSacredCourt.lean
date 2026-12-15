import VerifiedTalmud.Catalog
/-! 56a:4–10. Record permission to eat, permission to slaughter and liability for impure entry, in order. Use Rava’s proposed correction for chambers built on ordinary ground. Hold the entrance condition satisfied. The final argument distinguishes general sanctity from the specific eating allowance. -/
namespace Talmud.ChambersOpenToTheSacredCourt
open Catalog

def paragraph4 : List String := ["ואלא", "למעוטי", "לשכות", "ואי", "בנויות", "בחול", "ופתוחות", "לקדש", "והתנן", "תוכן", "קודש", "מדרבנן"]
def paragraph5 : List String := ["ודאורייתא", "לא", "והתניא", "לשכות", "בנויות", "בחול", "ופתוחות", "לקדש", "מנין", "שהכהנים", "נכנסין", "לשם", "ואוכלין", "שם", "קדשי", "קדשים", "ושירי", "מנחה", "תלמוד", "לומר", "(ויקרא", "ו,", "ט)", "בחצר", "אהל", "מועד", "יאכלוה", "התורה", "ריבתה", "חצירות", "הרבה", "אצל", "אכילה", "אחת"]
def paragraph6 : List String := ["אמר", "רבא", "לאכילה", "שאני"]
def paragraph7 : List String := ["אבל", "לענין", "טומאה", "לא", "והתניא", "לשכות", "הבנויות", "לחול", "ופתוחות", "לקודש", "כהנים", "נכנסין", "לשם", "ואוכלין", "שם", "קדשי", "קדשים", "ואין", "שוחטין", "שם", "קדשים", "קלים", "וחייבין", "משום", "טומאה"]
def paragraph8 : List String := ["לאו", "אמרת", "אין", "שוחטין", "תני", "נמי", "אין", "חייבין"]
def paragraph9 : List String := ["בשלמא", "אין", "שוחטין", "בעינא", "כנגד", "הפתח", "וליכא", "אלא", "אין", "חייבין", "אמאי"]
def paragraph10 : List String := ["וליטעמיך", "אין", "שוחטין", "מי", "לא", "עסקינן", "דאיכא", "שחיטה", "כנגד", "הפתח", "דאי", "ליכא", "למאי", "איצטריך", "אלא", "אף", "על", "גב", "דקא", "שחיט", "כנגד", "הפתח", "תני", "אין", "שוחטין", "משום", "דלא", "קדיש", "תני", "נמי", "אין", "חייבין"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev permissions (sacred facing eatingExtension : Bool) := (sacred || eatingExtension, sacred && facing, sacred)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 46).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 4).take 4 = ["בנויות", "בחול", "ופתוחות", "לקדש"] ∧
     (words.drop 39).take 7 = ["התורה", "ריבתה", "חצירות", "הרבה", "אצל", "אכילה", "אחת"] ∧
     (words.drop 46).take 4 = ["אמר", "רבא", "לאכילה", "שאני"]) ∧
    (permissions false f true = (true,false,false)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 86).take 4 = ["בעינא", "כנגד", "הפתח", "וליכא"] ∧
     (words.drop 109).take 13 = ["אף", "על", "גב", "דקא", "שחיט", "כנגד", "הפתח", "תני", "אין", "שוחטין", "משום", "דלא", "קדיש"]) ∧
    ((permissions s true true).2.1 = false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ChambersOpenToTheSacredCourt
