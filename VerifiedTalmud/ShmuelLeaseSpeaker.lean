import VerifiedTalmud.Catalog
/-! 104a:4–5. Use Shmuel’s distinction. True denotes a tenant speaking, false a lessor. Keep the wording fixed. Under this distinction reverse both speaker roles. Agreement is preserved even though both readings change. -/
namespace Talmud.ShmuelLeaseSpeaker
open Catalog

def paragraph4 : List String := ["כרמא", "אני", "מוכר", "לך", "אע\"פ", "שאין", "בו", "גפנים", "הגיעו", "שלא", "מכר", "לו", "אלא", "שמא", "והוא", "דמתקרי", "כרמא", "פרדס", "אני", "מוכר", "לך", "אע\"פ", "שאין", "בו", "רמונים", "הגיעו", "שלא", "מכר", "לו", "אלא", "שמא", "והוא", "דמתקרי", "פרדסא", "אלמא", "אמר", "ליה", "שמא", "בעלמא", "אמרי", "לך", "הכא", "נמי", "נימא", "ליה", "שמא", "בעלמא", "אמרי", "לך"]
def paragraph5 : List String := ["אמר", "שמואל", "לא", "קשיא", "הא", "דאמר", "ליה", "מחכיר", "לחוכר", "הא", "דאמר", "ליה", "חוכר", "למחכיר", "אמר", "ליה", "מחכיר", "לחוכר", "שמא", "בעלמא", "א\"ל", "א\"ל", "חוכר", "למחכיר", "קפידא"]

def words : List String := paragraph4 ++ paragraph5
abbrev insist (tenant : Bool) := tenant

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 50).take 1 = ["שמואל"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 63).take 7 = ["אמר", "ליה", "מחכיר", "לחוכר", "שמא", "בעלמא", "א\"ל"] ∧
     (words.drop 70).take 4 = ["א\"ל", "חוכר", "למחכיר", "קפידא"]) ∧
    ((insist a || insist b) = true ∧ (insist a && insist b) = false ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 53).take 10 = ["הא", "דאמר", "ליה", "מחכיר", "לחוכר", "הא", "דאמר", "ליה", "חוכר", "למחכיר"]) ∧
    ((insist (!a) = insist (!b) ↔ insist a = insist b) ∧ insist a ≠ insist (!a)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ShmuelLeaseSpeaker
