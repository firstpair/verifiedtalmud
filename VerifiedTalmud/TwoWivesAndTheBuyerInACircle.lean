import VerifiedTalmud.Catalog
/-! 95a:3–4. Number the second wife 0, the first 1 and the buyer 2: each collects from the next in turn, and after three steps the claim returns to where it began, until they compromise. The flags mark her written waiver and an act of acquisition taken from her. A waiver alone says nothing; here they acquired it from her. -/
namespace Talmud.TwoWivesAndTheBuyerInACircle
open Catalog

def paragraph3 : List String := ["מתני׳", "מי", "שהיה", "נשוי", "ב'", "נשים", "ומכר", "את", "שדהו", "וכתבה", "ראשונה", "ללוקח", "דין", "ודברים", "אין", "לי", "עמך", "השניה", "מוציאה", "מהלוקח", "וראשונה", "מן", "השניה", "והלוקח", "מן", "הראשונה", "וחוזרות", "חלילה", "עד", "שיעשו", "פשרה", "ביניהם", "וכן", "בעל", "חוב", "וכן", "אשה", "בעלת", "חוב:"]
def paragraph4 : List String := ["גמ׳", "וכי", "כתבה", "ליה", "מאי", "הוי", "והתניא", "האומר", "לחבירו", "דין", "ודברים", "אין", "לי", "על", "שדה", "זו", "ואין", "לי", "עסק", "בה", "וידי", "מסולקת", "הימנה", "לא", "אמר", "כלום", "הכא", "במאי", "עסקינן", "בשקנו", "מידה"]

def words : List String := paragraph3 ++ paragraph4
abbrev next (who : Nat) : Nat := (who + 1) % 3
abbrev binding (wroteWaiver kinyan : Bool) := wroteWaiver && kinyan

theorem textualCase (n : Nat) :
    ((words.drop 17).take 9 = ["השניה", "מוציאה", "מהלוקח", "וראשונה", "מן", "השניה", "והלוקח", "מן", "הראשונה"]) ∧
    (next 0 = 1 ∧ next 2 = 0 ∧ next (next (next n)) = n % 3) := by
  refine ⟨by decide, ?_⟩
  unfold next
  omega

theorem consequence (k : Bool) :
    ((words.drop 65).take 5 = ["הכא", "במאי", "עסקינן", "בשקנו", "מידה"]) ∧
    (binding true false = false ∧ binding true true = true ∧ binding false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.TwoWivesAndTheBuyerInACircle
