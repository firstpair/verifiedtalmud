import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.StudyBreadth
open Catalog

/- SOURCE: Berakhot 20a:4–5.
MODELING: Rav Pappa contrasts an earlier focus on Nezikin with teaching six orders. Test a single minimum breadth as an explanation for rain, without generalizing the anecdote. -/

def predicts (epoch : Person) (k : Nat) := k ≤ (if epoch=«rav-yehudah-b-yechezkel» then 1 else 6)

def attribution4 : List String := ["אמר", "ליה", "רב", "פפא", "לאביי", "מאי", "שנא", "ראשונים", "דאתרחיש", "להו", "ניסא", "ומאי", "שנא", "אנן", "דלא", "מתרחיש", "לן", "ניסא", "אי", "משום", "תנויי", "בשני", "דרב", "יהודה", "כולי", "תנויי", "בנזיקין", "הוה", "ואנן", "קא", "מתנינן", "שיתא", "סדרי", "וכי", "הוה", "מטי", "רב", "יהודה", "בעוקצין", "האשה", "שכובשת", "ירק", "בקדרה", "ואמרי", "לה", "זיתים", "שכבשן", "בטרפיהן", "טהורים", "אמר", "הויות", "דרב", "ושמואל", "קא", "חזינא", "הכא", "ואנן", "קא", "מתנינן", "בעוקצין", "תליסר", "מתיבתא", "ואילו", "רב", "יהודה", "כי", "הוה", "שליף", "חד", "מסאניה", "אתי", "מטרא", "ואנן", "קא", "מצערינן", "נפשין", "ומצוח", "קא", "צוחינן", "ולית", "דמשגח", "בן"]
def attribution5 : List String := ["אמר", "ליה", "קמאי", "הוו", "קא", "מסרי", "נפשייהו", "אקדושת", "השם", "אנן", "לא", "מסרינן", "נפשין", "אקדושת", "השם", "כי", "הא", "דרב", "אדא", "בר", "אהבה", "חזייה", "לההיא", "כותית", "דהות", "לבישא", "כרבלתא", "בשוקא", "סבר", "דבת", "ישראל", "היא", "קם", "קרעיה", "מינה", "אגלאי", "מילתא", "דכותי", "היא", "שיימוה", "בארבע", "מאה", "זוזי", "א\"ל", "מה", "שמך", "אמרה", "ליה", "מתון", "אמר", "לה", "מתון", "מתון", "ארבע", "מאה", "זוזי", "שויא:"]

def participant (p : Person) : Bool :=
  if p = «abaye» then decide ((attribution4.drop 4).take 1 = ["לאביי"]) else
  if p = «rav» then decide ((attribution4.drop 51).take 2 = ["דרב", "ושמואל"]) else
  if p = «shmuel-(amora)» then decide ((attribution4.drop 52).take 1 = ["ושמואל"]) else
  if p = «rav-adda-bar-ahava-unspecified» then decide ((attribution5.drop 17).take 4 = ["דרב", "אדא", "בר", "אהבה"]) else
  if p = «matun-berakhot-marketplace» then decide ((attribution5.drop 46).take 3 = ["אמרה", "ליה", "מתון"]) else
  false

theorem monotone (k : Nat) : (participant «abaye» = true ∧
     participant «rav» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rav-adda-bar-ahava-unspecified» = true ∧
     participant «matun-berakhot-marketplace» = true) ∧
    (predicts «rav-yehudah-b-yechezkel» k → predicts «rav-pappa» k) := by
  refine ⟨by decide, ?_⟩
  have h : «rav-pappa» ≠ «rav-yehudah-b-yechezkel» := by decide
  simp [predicts,h]; omega

theorem separate (k : Nat) : (participant «abaye» = true ∧
     participant «rav» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rav-adda-bar-ahava-unspecified» = true ∧
     participant «matun-berakhot-marketplace» = true) ∧
    (predicts «rav-pappa» k ∧ ¬predicts «rav-yehudah-b-yechezkel» k ↔ 2≤k ∧ k≤6) := by
  refine ⟨by decide, ?_⟩
  have h : «rav-pappa» ≠ «rav-yehudah-b-yechezkel» := by decide
  simp [predicts,h]; omega

end Talmud.StudyBreadth
