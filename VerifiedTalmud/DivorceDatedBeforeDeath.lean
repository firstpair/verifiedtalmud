import VerifiedTalmud.Catalog
/-! 2b:8–9. The first flag marks a divorce that takes effect after death, the second one that takes effect from now on condition; the first alone is void. Rav Yehuda reports from Shmuel that the court of the anointers holds like Rabbi Yosei: the date on the document shows it takes effect from then. The first flag marks Rabbi Yosei’s view, the second a dated document. -/
namespace Talmud.DivorceDatedBeforeDeath
open Catalog

def paragraph8 : List String := ["אין", "גט", "לאחר", "מיתה", "הא", "תנא", "ליה", "רישא", "הרי", "זה", "גיטיך", "אם", "מתי", "הרי", "זה", "גיטיך", "מחולי", "זה", "הרי", "זה", "גיטיך", "לאחר", "מיתה", "לא", "אמר", "כלום"]
def paragraph9 : List String := ["דלמא", "לאפוקי", "מדרבותינו", "דתניא", "ורבותינו", "התירוה", "להנשא", "ואמרינן", "מאן", "רבותינו", "אמר", "רב", "יהודה", "אמר", "שמואל", "בי", "דינא", "דשרו", "משחא", "סברי", "לה", "כרבי", "יוסי", "דאמר", "זמנו", "של", "שטר", "מוכיח", "עליו"]

def words : List String := paragraph8 ++ paragraph9
abbrev validDivorce (afterDeath fromNow : Bool) := !afterDeath || fromNow
abbrev effectiveFromDate (yoseView dated : Bool) := yoseView && dated

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 37).take 4 = ["רב", "יהודה", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 39).take 3 = ["אמר", "שמואל", "בי"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 47).take 2 = ["כרבי", "יוסי"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 18).take 8 = ["הרי", "זה", "גיטיך", "לאחר", "מיתה", "לא", "אמר", "כלום"]) ∧
    (validDivorce true false = false ∧ validDivorce false n = true ∧ validDivorce true true = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (d y : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 45).take 10 = ["סברי", "לה", "כרבי", "יוסי", "דאמר", "זמנו", "של", "שטר", "מוכיח", "עליו"]) ∧
    (effectiveFromDate true true = true ∧ effectiveFromDate false d = false ∧ effectiveFromDate y false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases y <;> decide

end Talmud.DivorceDatedBeforeDeath
