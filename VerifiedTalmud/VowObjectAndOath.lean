import VerifiedTalmud.Catalog
/-! 2b:3. The direction of the restriction explains the ordering of the introductory clauses. -/
namespace Talmud.VowObjectAndOath
open Catalog

def words : List String := ["וליתני", "כינוי", "שבועות", "בתר", "נדרים", "איידי", "דתנא", "נדרים", "דמיתסר", "חפצא", "עליה", "תנא", "נמי", "חרמים", "דמיתסר", "חפצא", "עליה", "לאפוקי", "שבועה", "דקאסר", "נפשיה", "מן", "חפצא"]

inductive Kind where | vow | dedication | oath
def onObject : Kind → Bool
  | .oath => false
  | _ => true

theorem sameObject  :
    ((words.drop 7).take 4 = ["נדרים", "דמיתסר", "חפצא", "עליה"] ∧
     (words.drop 13).take 4 = ["חרמים", "דמיתסר", "חפצא", "עליה"] ∧
     (words.drop 18).take 5 = ["שבועה", "דקאסר", "נפשיה", "מן", "חפצא"]) ∧
    (onObject .vow = onObject .dedication ∧ onObject .vow ≠ onObject .oath) := by
  refine ⟨by decide, ?_⟩
  decide

theorem exception (k : Kind) :
    ((words.drop 17).take 6 = ["לאפוקי", "שבועה", "דקאסר", "נפשיה", "מן", "חפצא"]) ∧
    (onObject k = false ↔ k = .oath) := by
  refine ⟨by decide, ?_⟩
  cases k <;> simp [onObject]

end Talmud.VowObjectAndOath
