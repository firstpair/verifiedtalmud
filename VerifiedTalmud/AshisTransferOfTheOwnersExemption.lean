import VerifiedTalmud.Catalog
/-! 78a:15. Both flags stand for exemption. Fix the tereifa case in Rav Ashi’s reasoning. Formalize the cited implication without claiming its converse. -/
namespace Talmud.AshisTransferOfTheOwnersExemption
open Catalog

def words : List String := ["רב", "אשי", "אמר", "אפילו", "שור", "טריפה", "נמי", "שהרג", "פטור", "מאי", "טעמא", "כיון", "דאילו", "בעלים", "הוו", "פטירי", "שור", "נמי", "פטור:"]

abbrev follows (owner ox : Bool) := owner = true → ox = true
abbrev teacher := «rav-ashi»

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 9 = ["רב", "אשי", "אמר", "אפילו", "שור", "טריפה", "נמי", "שהרג", "פטור"] ∧
     (words.drop 11).take 8 = ["כיון", "דאילו", "בעלים", "הוו", "פטירי", "שור", "נמי", "פטור:"]) ∧
    (teacher = «rav-ashi» ∧ (follows true x ↔ x = true)) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 11).take 8 = ["כיון", "דאילו", "בעלים", "הוו", "פטירי", "שור", "נמי", "פטור:"]) ∧
    (¬ follows a b ↔ a = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AshisTransferOfTheOwnersExemption
