import VerifiedTalmud.Catalog
/-! 91a:6–7. Rav Hamnuna’s reply distinguishes what the husband knows about the event from the specific claim. The numbered identity is unresolved. The model tests the premise of the objection and makes no independent judgment about credibility. -/
namespace Talmud.KnowledgeOfAnEventAndOfItsDetails
open Catalog

def paragraph6 : List String := ["השמים", "ביני", "לבינך", "דמשנה", "אחרונה", "תהוי", "תיובתא", "דרב", "המנונא", "והא", "הכא", "דידעה", "היא", "ובעלה", "ידע", "בה", "וקתני", "דלא", "מהימנא"]
def paragraph7 : List String := ["קסבר", "רב", "המנונא", "הכא", "נמי", "היא", "גופה", "אמרה", "נהי", "דבביאה", "ידע", "ביורה", "כחץ", "מי", "ידע", "ומשום", "הכי", "משקרא"]

def words : List String := paragraph6 ++ paragraph7
abbrev sharedKnowledge (event detail : Bool) := event && detail

theorem textualCase  :
    ((words.drop 5).take 4 = ["תהוי", "תיובתא", "דרב", "המנונא"] ∧
     (words.drop 27).take 7 = ["נהי", "דבביאה", "ידע", "ביורה", "כחץ", "מי", "ידע"]) ∧
    (sharedKnowledge true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e d : Bool) :
    ((words.drop 27).take 7 = ["נהי", "דבביאה", "ידע", "ביורה", "כחץ", "מי", "ידע"]) ∧
    (sharedKnowledge e d ≠ e ↔ e = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases d <;> decide

end Talmud.KnowledgeOfAnEventAndOfItsDetails
