import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 44a:1–2, 44a:3, 44a:8. In the proposed reading of the cow and cloak, sale supplies the required change of possession. Its effect depends on prior despair of recovery. Keep payment as a separate possible benefit. The proposed answer assumes the robber died and the children have no liability in the stated case. Abaye later questions the reading. Follow Ravin bar Shmuel’s report in Shmuel’s name. For a simple loan without special security, the continuation excludes movables already sold. Assume qualifying land. -/
namespace Talmud.MovablesAfterRobberyAndSale
open Catalog

def paragraph1 : List String := ["ולוקמה", "בגזלן"]
def paragraph2 : List String := ["משום", "דקא", "בעי", "למיתנא", "סיפא", "מכר", "לו", "פרה", "מכר", "לו", "טלית", "דדוקא", "מכר", "דהוה", "ליה", "יאוש", "ושינוי", "רשות", "אבל", "לא", "מכר", "דהדרא", "ליה", "לא", "תנא", "רישא", "נמי", "מכר"]
def paragraph3 : List String := ["וסיפא", "נמי", "נהי", "דמייאש", "מגופיה", "מדמיה", "מי", "מייאש", "לא", "צריכא", "דמית", "גזלן", "דתנן", "הגוזל", "ומאכיל", "את", "בניו", "והניח", "לפניהם", "פטורים", "מלשלם"]
def paragraph8 : List String := ["ודוקא", "בית", "או", "שדה", "אבל", "פרה", "וטלית", "לא", "מיבעיא"]
def context44ap6 : List String := ["ועוד", "קשיא", "ליה", "לאביי", "מפני", "שאחריותו", "עליו", "ואין", "אחריותו", "עליו", "מפני", "שהיא", "חוזרת", "לו", "ואינה", "חוזרת", "לו", "מיבעי", "ליה"]
def context44ap7 : List String := ["אלא", "כדרבין", "בר", "שמואל", "דאמר", "רבין", "בר", "שמואל", "משמיה", "דשמואל", "המוכר", "שדה", "לחבירו", "שלא", "באחריות", "אין", "מעיד", "לו", "עליה", "מפני", "שמעמידה", "בפני", "בעל", "חובו"]
def context44bp1 : List String := ["בסתמא", "דלא", "משתעבדא", "ליה", "מאי", "טעמא", "מטלטלי", "נינהו", "ומטלטלי", "לבע\"ח", "לא", "משתעבדי", "ואע\"ג", "דכתב", "ליה", "מגלימא", "דעל", "כתפיה", "הני", "מילי", "דאיתנהו", "בעינייהו", "אבל", "ליתנהו", "בעינייהו", "לא"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph8

def objectClaim (despair sold : Bool) := !(despair && sold)
def stake (item money : Bool) := item || money
def ordinaryLien (land retained : Bool) := land || retained

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context44ap6.drop 1).take 3 = ["קשיא", "ליה", "לאביי"]) else
  if p = «ravin-b-shmuel» then decide ((context44ap7.drop 4).take 4 = ["דאמר", "רבין", "בר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((context44ap7.drop 8).take 2 = ["משמיה", "דשמואל"]) else
  false

theorem transfer (despair : Bool) :
    ((words.drop 0).take 2 = ["ולוקמה", "בגזלן"] ∧
     (words.drop 15).take 5 = ["דהוה", "ליה", "יאוש", "ושינוי", "רשות"]) ∧
    ((objectClaim despair false ≠ objectClaim despair true ↔ despair = true)) := by
  refine ⟨by decide, ?_⟩
  cases despair <;> decide

theorem value (payable : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 35).take 7 = ["מדמיה", "מי", "מייאש", "לא", "צריכא", "דמית", "גזלן"]) ∧
    (stake (objectClaim true true) payable = payable) := by
  refine ⟨by decide, ?_⟩
  cases payable <;> decide

theorem soldChattel (land : Bool) :
    (inPassage «ravin-b-shmuel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (context44bp1.drop 6).take 6 = ["מטלטלי", "נינהו", "ומטלטלי", "לבע\"ח", "לא", "משתעבדי"] ∧
     (words.drop 51).take 9 = ["ודוקא", "בית", "או", "שדה", "אבל", "פרה", "וטלית", "לא", "מיבעיא"]) ∧
    ((ordinaryLien land true ≠ ordinaryLien land false ↔ land = false)) := by
  refine ⟨by decide, ?_⟩
  cases land <;> decide

end Talmud.MovablesAfterRobberyAndSale
