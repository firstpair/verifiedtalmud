import VerifiedTalmud.Catalog
/-! 106a:3, 106a:15. Distinguish the observed loss from a counterfactual harvest. The owner can maintain that the wheat would have survived. Shmuel later uses a related argument for a field left unsown. The goats’ unaided rescue is the exceptional case. The proposed lesser rescue requires a shepherd. The model separates their predictions, matching the difficulty left at the turn of the page without presuming that either miracle occurs. -/
namespace Talmud.UnplantedWheatAndTheAbsentShepherd
open Catalog

def paragraph3 : List String := ["מסתברא", "דאמר", "ליה", "אי", "זרעתה", "חיטי", "הוה", "מקיים", "בי", "ותגזר", "אומר", "ויקם", "לך", "ועל", "דרכיך", "נגה", "אור"]
def paragraph15 : List String := ["משום", "דאמר", "ליה", "אי", "הוית", "חזית", "לאיתרחושי", "לך", "ניסא", "הוה", "איתרחיש", "לך", "ניסא", "כר'", "חנינא", "בן", "דוסא", "דמתיין", "עיזי", "דובי", "בקרנייהו", "ונימא", "ליה", "נהי", "דלניסא", "רבה", "לא", "הוה", "חזינא", "לניסא", "זוטא"]
def context106ap13 : List String := ["אמר", "שמואל", "לא", "שנו", "אלא", "שזרעה", "וצמחה", "ואכלה", "חגב", "אבל", "לא", "זרעה", "כלל", "לא", "דאמר", "ליה", "אילו", "זרעתה", "הוה", "מקיים", "בי", "(תהלים", "לז,", "יט)", "לא", "יבשו", "בעת", "רעה", "ובימי", "רעבון", "ישבעו"]
def context106ap14 : List String := ["מתיב", "רב", "ששת", "רועה", "שהיה", "רועה", "והניח", "עדרו", "ובא", "לעיר", "ובא", "זאב", "וטרף", "ובא", "ארי", "ודרס", "אין", "אומרים", "אילו", "היה", "שם", "היה", "מציל", "אלא", "אומדין", "אותו", "אם", "יכול", "להציל", "חייב", "ואם", "לאו", "פטור", "ואמאי", "נימא", "ליה", "אי", "הוית", "התם", "הוה", "מקיים", "בי", "(שמואל", "א", "יז,", "לו)", "גם", "את", "הארי", "גם", "(את)", "הדוב", "הכה", "עבדך"]
def context106ap2 : List String := ["אמר", "ליה", "זרעה", "חיטי", "ואזל", "הוא", "וזרעה", "שערי", "ואשתדוף", "רובא", "דבאגא", "ואשתדוף", "נמי", "הנך", "שערי", "דיליה", "מאי", "מי", "אמרינן", "דאמר", "ליה", "אילו", "זרעתה", "חיטי", "הוה", "נמי", "משתדפא", "או", "דלמא", "מצי", "אמר", "ליה", "אילו", "זרעתה", "חיטי", "הוה", "מקיים", "בי", "(איוב", "כב,", "כח)", "ותגזר", "אומר", "ויקם", "לך"]
def context106bp1 : List String := ["חזינא", "קשיא"]
def words : List String := paragraph3 ++ paragraph15

def fit (actualBarleyFailed wheatWouldFail : Bool) := actualBarleyFailed && !wheatWouldFail
def saved (shepherd modest exceptional : Bool) := exceptional || (shepherd && modest)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-dosa» then decide ((words.drop 31).take 3 = ["חנינא", "בן", "דוסא"]) else
  if p = «shmuel-(amora)» then decide ((context106ap13.drop 0).take 2 = ["אמר", "שמואל"]) else
  if p = «rav-sheshet» then decide ((context106ap14.drop 0).take 3 = ["מתיב", "רב", "ששת"]) else
  false

theorem counterfactual (observed : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (context106ap2.drop 2).take 6 = ["זרעה", "חיטי", "ואזל", "הוא", "וזרעה", "שערי"] ∧
     (words.drop 3).take 10 = ["אי", "זרעתה", "חיטי", "הוה", "מקיים", "בי", "ותגזר", "אומר", "ויקם", "לך"]) ∧
    (fit true false = true ∧ (fit observed true = false ∧ fit observed false = observed)) := by
  refine ⟨by decide, ?_⟩
  cases observed <;> decide

theorem twoScales (modest great : Bool) :
    (inPassage «rabbi-chanina-b-dosa» = true ∧
     inPassage «rav-sheshet» = true ∧
     (context106bp1.drop 0).take 2 = ["חזינא", "קשיא"] ∧
     (words.drop 30).take 8 = ["כר'", "חנינא", "בן", "דוסא", "דמתיין", "עיזי", "דובי", "בקרנייהו"] ∧
     (words.drop 46).take 2 = ["לניסא", "זוטא"]) ∧
    (saved true modest great ≠ saved false modest great ↔ modest = true ∧ great = false) := by
  refine ⟨by decide, ?_⟩
  cases modest <;> cases great <;> decide

end Talmud.UnplantedWheatAndTheAbsentShepherd
