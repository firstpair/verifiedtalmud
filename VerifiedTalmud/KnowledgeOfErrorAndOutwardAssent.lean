import VerifiedTalmud.Catalog
/-! 3b:3–4. For the qualified participant who knows of the error, action with or after the court cannot establish reliance even on a completed ruling. Assume all other judges assent. The nod supplies outward completion. The informed judge still lacks the other person’s ground for exemption. -/
namespace Talmud.KnowledgeOfErrorAndOutwardAssent
open Catalog

def paragraph3 : List String := ["[תנן]", "הורו", "ב\"ד", "וידע", "אחד", "מהן", "שטעו", "או", "תלמיד", "וראוי", "להוראה", "והלך", "ועשה", "על", "פיהם", "בין", "שעשו", "ועשה", "עמהן", "ובין", "שעשו", "ועשה", "אחריהן", "ובין", "שלא", "עשו", "ועשה", "ה\"ז", "חייב", "מפני", "שלא", "תלה", "בב\"ד"]
def paragraph4 : List String := ["האי", "הוא", "דחייב", "הא", "אחר", "פטור", "ואמאי", "הא", "לא", "נגמרה", "הוראה", "הכא", "במאי", "עסקינן", "כגון", "שהרכין", "ההוא", "אחד", "מהן", "בראשו"]

def words : List String := paragraph3 ++ paragraph4
abbrev relies155 (complete knows : Bool) := complete && !knows

theorem textualCase (c : Bool) :
    ((words.drop 3).take 4 = ["וידע", "אחד", "מהן", "שטעו"] ∧
     (words.drop 15).take 4 = ["בין", "שעשו", "ועשה", "עמהן"] ∧
     (words.drop 29).take 4 = ["מפני", "שלא", "תלה", "בב\"ד"]) ∧
    (relies155 c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (nod : Bool) :
    ((words.drop 33).take 6 = ["האי", "הוא", "דחייב", "הא", "אחר", "פטור"] ∧
     (words.drop 48).take 5 = ["שהרכין", "ההוא", "אחד", "מהן", "בראשו"]) ∧
    (relies155 nod false ≠ relies155 nod true ↔ nod = true) := by
  refine ⟨by decide, ?_⟩
  cases nod <;> decide

end Talmud.KnowledgeOfErrorAndOutwardAssent
