import VerifiedTalmud.Catalog
/-! 102a:9–10. Hold physical guarding absent. Test the objection before adding the reported behavior. Model the specific route through publicity and withdrawal in this lost-property case. -/
namespace Talmud.PublicKnowledgeAndTheUnguardedCourtyard
open Catalog

def paragraph9 : List String := ["אי", "הכי", "אימא", "סיפא", "יצא", "לו", "שם", "מציאה", "בעיר", "דבריו", "קיימין", "ואי", "בחצר", "שאינה", "משתמרת", "כי", "יצא", "לו", "שם", "מציאה", "בעיר", "מאי", "הוי"]
def paragraph10 : List String := ["כיון", "דיצא", "לו", "שם", "מציאה", "בעיר", "מיבדל", "בדילי", "אינשי", "מינה", "והויא", "לה", "כחצר", "המשתמרת"]

def words : List String := paragraph9 ++ paragraph10
abbrev effectiveGuard (physical publicKnowledge withdraw : Bool) := physical || (publicKnowledge && withdraw)

theorem textualCase (p : Bool) :
    ((words.drop 11).take 12 = ["ואי", "בחצר", "שאינה", "משתמרת", "כי", "יצא", "לו", "שם", "מציאה", "בעיר", "מאי", "הוי"]) ∧
    (effectiveGuard false p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p w : Bool) :
    ((words.drop 23).take 14 = ["כיון", "דיצא", "לו", "שם", "מציאה", "בעיר", "מיבדל", "בדילי", "אינשי", "מינה", "והויא", "לה", "כחצר", "המשתמרת"]) ∧
    (effectiveGuard false p w = effectiveGuard true false false ↔ p = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases w <;> decide

end Talmud.PublicKnowledgeAndTheUnguardedCourtyard
