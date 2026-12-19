import VerifiedTalmud.Catalog
/-! 41b:5–6. Within Rava’s inquiry about Rabbi Yishmael, test the assumption that uncertainty alone already prevents offering. Then no extra exclusion is needed, whatever one infers from the first occurrence. The objection to the later Rabbis assumes one term already suffices there. The subsequent answer identifies two terms, reopening the possibility of needing both. The test concerns the premise of sufficiency. -/
namespace Talmud.ExclusionAndUncertainStatus
open Catalog

def paragraph5 : List String := ["מני", "אילימא", "ת\"ק", "ספיקא", "הוא", "ואתי", "קרא", "למעוטי", "ספיקא"]
def paragraph6 : List String := ["אלא", "רבנן", "בתראי", "מחד", "קרא", "נפקי", "דהא", "גבי", "בכור", "חד", "זכר", "הוא", "דכתיב", "קא", "מעטי", "כולהו", "מינייהו"]

def words : List String := paragraph5 ++ paragraph6
def context41bp1 : List String := ["בעי", "רבא", "מאי", "טעמא", "דרבי", "ישמעאל", "מיפשט", "פשיטא", "ליה", "אנדרוגינוס", "בכור", "הוא", "ומומו", "עמו", "או", "דילמא", "ספוקי", "מספקא", "ליה", "ואם", "תימצא", "לומר", "קאמר", "אם", "תימצא", "לומר", "בכור", "הוא", "הרי", "מומו", "עמו"]
def context41bp4 : List String := ["ת\"ש", "(ויקרא", "א", "ג)", "זכר", "ולא", "נקבה", "כשהוא", "אומר", "למטה", "זכר", "שאין", "ת\"ל", "מה", "ת\"ל", "להוציא", "טומטום", "ואנדרוגינוס"]
def context41bp8 : List String := ["לעולם", "רבנן", "בתראי", "וגבי", "בכור", "תרתי", "קראי", "כתיב", "הזכר", "והזכרים:"]
def needsExtra (uncertain firstSufficient : Bool) := !uncertain && !firstSufficient
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context41bp1.drop 1).take 1 = ["רבא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((context41bp1.drop 4).take 2 = ["דרבי", "ישמעאל"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 3).take 6 = ["ספיקא", "הוא", "ואתי", "קרא", "למעוטי", "ספיקא"]) ∧
    (((context41bp4.drop 15).take 3 = ["להוציא", "טומטום", "ואנדרוגינוס"]) ∧ (needsExtra true x = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (x : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 12).take 3 = ["מחד", "קרא", "נפקי"] ∧
     (words.drop 18).take 4 = ["חד", "זכר", "הוא", "דכתיב"]) ∧
    (((context41bp4.drop 15).take 3 = ["להוציא", "טומטום", "ואנדרוגינוס"] ∧ (context41bp8.drop 5).take 5 = ["תרתי", "קראי", "כתיב", "הזכר", "והזכרים:"]) ∧ (needsExtra false x = true ↔ x = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.ExclusionAndUncertainStatus
