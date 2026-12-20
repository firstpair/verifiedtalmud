import VerifiedTalmud.Catalog
/-! 34b:1–2, 34b:3–4, 34b:14. The same two readings arise for the keeper and his heirs. Assume that heirs may stand by the original undertaking. Compare a delaying refusal with retraction, without choosing between them. Compare a strict personal-favor interpretation with full succession. Either set of children or both together make the answers differ. These extreme readings organize the questions left open. The question joins Shmuel’s allocation of the oath with Rav Huna’s oath of nonpossession. Rava’s example of witnessed destruction precludes production. Rav Yosef instead considers witnessed theft with possible recovery. -/
namespace Talmud.TheKeepersSuccessorsAndThePledge
open Catalog

def paragraph1 : List String := ["וחזר", "ואמר", "איני", "משלם", "מאי", "מי", "אמרינן", "מהדר", "קא", "הדר", "ביה", "או", "דלמא", "במלתיה", "קאי", "ודחויי", "הוא", "דקא", "מדחי", "ליה"]
def paragraph2 : List String := ["אמר", "הריני", "משלם", "ומת", "ואמרו", "בניו", "אין", "אנו", "משלמין", "מאי", "מי", "אמרינן", "מהדר", "קא", "הדרי", "בהו", "או", "דלמא", "במלתא", "דאבוהון", "קיימי", "ודחויי", "הוא", "דקא", "מדחו", "ליה"]
def paragraph3 : List String := ["שלמו", "בנים", "מאי", "מצי", "אמר", "להו", "כי", "אקנאי", "כפילא", "לאבוכון", "דעבד", "לי", "נייח", "נפשאי", "לדידכו", "לא", "או", "דלמא", "לא", "שנא"]
def paragraph4 : List String := ["שילם", "לבנים", "מאי", "מצו", "אמרי", "ליה", "כי", "אקני", "לך", "אבונא", "כפילא", "דעבדת", "ליה", "נייח", "נפשיה", "אבל", "אנן", "לדידן", "לא", "או", "דלמא", "לא", "שנא", "שלמו", "בנים", "לבנים", "מאי"]
def paragraph14 : List String := ["ואם"]
def context34ap18 : List String := ["פשיטא", "אמר", "איני", "משלם", "וחזר", "ואמר", "הריני", "משלם", "הא", "קאמר", "הריני", "משלם", "אלא", "אמר", "הריני", "משלם"]
def context34bp5 : List String := ["שילם", "מחצה", "מאי", "שאל", "שתי", "פרות", "ושילם", "אחת", "מהן", "מאי", "שאל", "מן", "השותפין", "ושילם", "לאחד", "מהן", "מאי", "שותפין", "ששאלו", "ושילם", "אחד", "מהן", "מאי", "שאל", "מן", "האשה", "ושילם", "לבעלה", "מאי", "אשה", "ששאלה", "ושילם", "בעלה", "מאי", "תיקו"]
def context34bp12 : List String := ["אהייא", "אילימא", "אסיפא", "ותיפוק", "ליה", "דשבועה", "גבי", "מלוה", "היא", "דהא", "קא", "מודי", "מקצת", "הטענה", "אלא", "אמר", "שמואל", "ארישא"]
def context35ap1 : List String := ["איתא", "לדרב", "הונא", "כיון", "דמשתבע", "מלוה", "שאינה", "ברשותו", "היכי", "מצי", "מפיק", "לה", "אמר", "רבא", "שיש", "עדים", "שנשרפה"]
def context35ap2 : List String := ["אי", "הכי", "מהיכא", "מייתי", "לה", "אלא", "אמר", "רב", "יוסף", "שיש", "עדים", "שנגנבה", "סוף", "סוף", "מהיכא", "מייתי", "לה", "דטרח", "ומייתי", "לה"]
def context34bp13 : List String := ["מאי", "ארישא", "אסיפא", "דרישא", "סלע", "הלויתיך", "עליו", "שקל", "היה", "שוה", "והלה", "אומר", "לא", "כי", "אלא", "סלע", "הלויתני", "עליו", "שלשה", "דינרין", "היה", "שוה", "חייב", "דשבועה", "גבי", "לוה", "הוא", "ואמור", "רבנן", "לשתבע", "מלוה", "שמא", "ישבע", "זה", "ויוציא", "הלה", "את", "הפקדון"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph14

def standing (undertook delayOnly : Bool) := undertook && delayOnly
def extended (personal keeperChildren ownerChildren : Bool) :=
  !personal || !(keeperChildren || ownerChildren)
def productionRisk (destroyed recoverable : Bool) := !destroyed && recoverable

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context34bp12.drop 15).take 2 = ["אמר", "שמואל"]) else
  if p = «rav-huna» then decide ((context35ap1.drop 0).take 3 = ["איתא", "לדרב", "הונא"]) else
  if p = «rava» then decide ((context35ap1.drop 12).take 2 = ["אמר", "רבא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((context35ap2.drop 5).take 4 = ["אלא", "אמר", "רב", "יוסף"]) else
  false

theorem refusal (pledged : Bool) :
    ((context34ap18.drop 12).take 4 = ["אלא", "אמר", "הריני", "משלם"] ∧
     (words.drop 7).take 8 = ["מהדר", "קא", "הדר", "ביה", "או", "דלמא", "במלתיה", "קאי"] ∧
     (words.drop 32).take 9 = ["מהדר", "קא", "הדרי", "בהו", "או", "דלמא", "במלתא", "דאבוהון", "קיימי"]) ∧
    (standing pledged true ≠ standing pledged false ↔ pledged = true) := by
  refine ⟨by decide, ?_⟩
  cases pledged <;> decide

theorem successors (keepers owners : Bool) :
    ((context34bp5.drop 29).take 6 = ["אשה", "ששאלה", "ושילם", "בעלה", "מאי", "תיקו"] ∧
     (words.drop 52).take 4 = ["כי", "אקנאי", "כפילא", "לאבוכון"] ∧
     (words.drop 66).take 3 = ["שילם", "לבנים", "מאי"] ∧
     (words.drop 89).take 4 = ["שלמו", "בנים", "לבנים", "מאי"]) ∧
    (extended true keepers owners ≠ extended false keepers owners ↔ keepers = true ∨ owners = true) := by
  refine ⟨by decide, ?_⟩
  cases keepers <;> cases owners <;> decide

theorem oathRisk (canRecover : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (context34bp13.drop 31).take 7 = ["שמא", "ישבע", "זה", "ויוציא", "הלה", "את", "הפקדון"] ∧
     (words.drop 93).take 1 = ["ואם"]) ∧
    (productionRisk true canRecover = false ∧ (productionRisk false canRecover ≠ productionRisk true canRecover ↔ canRecover = true)) := by
  refine ⟨by decide, ?_⟩
  cases canRecover <;> decide

end Talmud.TheKeepersSuccessorsAndThePledge
