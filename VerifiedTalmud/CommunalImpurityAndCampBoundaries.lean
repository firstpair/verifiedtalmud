import VerifiedTalmud.Catalog
/-! 67a:3, 67a:6, 67a:9. For an offering brought in impurity, distinguish the continued exclusion of these eaters from exemption after the act. Compare a permission test inferred from lack of liability. Among the specified impurities only corpse impurity supplies this route for the community. Individual deferral can apply more widely. Contrast Rav Ḥisda’s positive-command explanation for the leper with actual entry permission in the Levite camp, illustrated by Moses carrying Joseph’s bones. The cited challenge imposes lashes on the leper. -/
namespace Talmud.CommunalImpurityAndCampBoundaries
open Catalog

def paragraph3 : List String := ["וכי", "תימא", "הכי", "נמי", "והתנן", "פסח", "הבא", "בטומאה", "לא", "יאכלו", "ממנו", "זבים", "וזבות", "נדות", "ויולדות", "ואם", "אכלו", "פטורין"]
def paragraph6 : List String := ["אלא", "הכי", "קאמר", "איש", "נדחה", "לפסח", "שני", "ואין", "ציבור", "נדחה", "לפסח", "שני", "אלא", "עבדי", "בטומאה", "וכי", "עבדי", "ציבור", "בטומאה", "בטמא", "מת", "אבל", "שאר", "טומאו'", "לא", "עבדי"]
def paragraph9 : List String := ["איתיביה", "מצורע", "שנכנס", "לפנים", "ממחיצתו", "בארבעים", "זבין", "וזבות", "שנכנסו", "לפנים", "ממחיצתן", "בארבעים", "וטמא", "מת", "מותר", "ליכנס", "למחנה", "לויה"]
def context67ap2 : List String := ["אמר", "אביי", "אי", "הכי", "לימא", "נמי", "יאמר", "זב", "וטמאי", "מתים", "ואל", "יאמר", "מצורע", "ואני", "אומר", "זב", "משתלח", "מצורע", "לא", "כ\"ש", "אלא", "יש", "לך", "שעה", "שמצורעין", "משתלחין", "ואין", "זבין", "וטמאי", "מתים", "משתלחין", "ואיזה", "זה", "פסח", "הבא", "בטומאה"]
def context67ap5 : List String := ["וכי", "תימא", "האי", "לנפש", "להכי", "הוא", "דאתא", "הטמא", "מת", "הוא", "דנדחה", "לפסח", "שני", "אבל", "שאר", "טמאין", "לא", "והתניא", "יכול", "לא", "יהו", "עושין", "פסח", "שני", "אלא", "טמאי", "מתים", "ושהיה", "בדרך", "רחוקה", "זבין", "ומצורעין", "ובועלי", "נדות", "מניין", "ת\"ל", "איש", "איש", "לנפש", "דכתב", "רחמנא", "למה", "לי"]
def context67ap7 : List String := ["אמר", "רב", "חסדא", "מצורע", "שנכנס", "לפנים", "ממחיצתו", "פטור", "שנאמר", "(ויקרא", "יג,", "מו)", "בדד", "ישב", "מחוץ", "למחנה", "מושבו"]
def context67ap10 : List String := ["ולא", "טמא", "מת", "בלבד", "אמרו", "אלא", "אפילו", "מת", "עצמו", "שנאמר", "(שמות", "יג,", "יט)", "ויקח", "משה", "את", "עצמות", "יוסף", "עמו", "עמו", "במחיצתו"]
def words : List String := paragraph3 ++ paragraph6 ++ paragraph9

def mayEat (excluded : Bool) := !excluded
def liable (excluded waived : Bool) := excluded && !waived
def proceedImpure (publicCase corpse : Bool) := publicCase && corpse
def strikes (barred positiveOnly : Bool) := barred && !positiveOnly

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context67ap2.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rav-chisda» then decide ((context67ap7.drop 0).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «moses» then decide ((context67ap10.drop 13).take 2 = ["ויקח", "משה"]) else
  if p = «joseph» then decide ((context67ap10.drop 16).take 2 = ["עצמות", "יוסף"]) else
  false

theorem noInference (x w : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 8).take 10 = ["לא", "יאכלו", "ממנו", "זבים", "וזבות", "נדות", "ויולדות", "ואם", "אכלו", "פטורין"]) ∧
    ((!liable x w) ≠ mayEat x ↔ x = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases w <;> decide

theorem twoRestrictions (c d : Bool) :
    ((context67ap5.drop 35).take 3 = ["ת\"ל", "איש", "איש"] ∧
     (words.drop 21).take 9 = ["איש", "נדחה", "לפסח", "שני", "ואין", "ציבור", "נדחה", "לפסח", "שני"] ∧
     (words.drop 37).take 7 = ["בטמא", "מת", "אבל", "שאר", "טומאו'", "לא", "עבדי"]) ∧
    (proceedImpure c d ≠ c ↔ c = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> decide

theorem differentReasons (b : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «moses» = true ∧
     inPassage «joseph» = true ∧
     (context67ap10.drop 19).take 2 = ["עמו", "במחיצתו"] ∧
     (words.drop 45).take 5 = ["מצורע", "שנכנס", "לפנים", "ממחיצתו", "בארבעים"] ∧
     (words.drop 56).take 6 = ["וטמא", "מת", "מותר", "ליכנס", "למחנה", "לויה"]) ∧
    (strikes b true = strikes false false ∧ (strikes b false ≠ strikes b true ↔ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.CommunalImpurityAndCampBoundaries
