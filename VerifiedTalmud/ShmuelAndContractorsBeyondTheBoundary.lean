import VerifiedTalmud.Catalog
/-! 12a:5. Taking only the first answer to the objection, Shmuel’s ordinary contractor rule changes for a prominent person beyond the boundary. Test prominence and helping with straw as separate alternatives. The two explanations differ in application precisely beyond the boundary when only one circumstance holds. -/
namespace Talmud.ShmuelAndContractorsBeyondTheBoundary
open Catalog

def words : List String := ["והאמר", "שמואל", "מקבלי", "קיבולת", "בתוך", "התחום", "אסור", "חוץ", "לתחום", "מותר", "אדם", "חשוב", "שאני", "ואיכא", "דאמרי", "סיועי", "סייע", "בתיבנא", "בהדייהו"]

def ordinary (outside : Bool) := outside
def qualified (outside prominent helped : Bool) := outside && !prominent && !helped

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 1 = ["שמואל"]) else
  false

theorem textualCase (o p : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 8 = ["מקבלי", "קיבולת", "בתוך", "התחום", "אסור", "חוץ", "לתחום", "מותר"] ∧
     (words.drop 10).take 3 = ["אדם", "חשוב", "שאני"]) ∧
    (ordinary o ≠ qualified o p false ↔ o = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases p <;> decide

theorem consequence (o p h : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 13).take 6 = ["ואיכא", "דאמרי", "סיועי", "סייע", "בתיבנא", "בהדייהו"]) ∧
    (qualified o p false ≠ qualified o false h ↔ o = true ∧ p ≠ h) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases p <;> cases h <;> decide

end Talmud.ShmuelAndContractorsBeyondTheBoundary
