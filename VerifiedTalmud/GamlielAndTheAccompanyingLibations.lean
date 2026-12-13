import VerifiedTalmud.Catalog
/-! 84a:2. Within the listed exceptions to removal, only Rabban Gamliel retains the libations both alone and when accompanying an offering. Rabbi Shimon alone loses the stated exception when the libations accompany the sacrifice. -/
namespace Talmud.GamlielAndTheAccompanyingLibations
open Catalog

def words : List String := ["נסכים", "הבאין", "בפני", "עצמן", "לדברי", "כולן", "ירדו", "לדברי", "ר\"ג", "ור\"ש", "לא", "ירדו", "נסכין", "הבאין", "עם", "הזבח", "לדברי", "כולן", "ירדו", "לדברי", "ר\"ג", "לחודיה", "לא", "ירדו"]

def keep (p : Person) (alone : Bool) := p = «rabban-gamliel» ∨ (p = «shimon-bar-yochai» ∧ alone = true)

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 8).take 1 = ["ר\"ג"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 9).take 1 = ["ור\"ש"]) else
  false

theorem textualCase (p : Person) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 4 = ["נסכים", "הבאין", "בפני", "עצמן"] ∧
     (words.drop 7).take 5 = ["לדברי", "ר\"ג", "ור\"ש", "לא", "ירדו"] ∧
     (words.drop 19).take 5 = ["לדברי", "ר\"ג", "לחודיה", "לא", "ירדו"]) ∧
    ((keep p true ∧ keep p false) ↔ p = «rabban-gamliel») := by
  refine ⟨by decide, ?_⟩
  simp [keep] <;> grind

theorem consequence (p : Person) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 7 = ["נסכין", "הבאין", "עם", "הזבח", "לדברי", "כולן", "ירדו"] ∧
     (words.drop 19).take 5 = ["לדברי", "ר\"ג", "לחודיה", "לא", "ירדו"]) ∧
    ((keep p true ∧ ¬ keep p false) ↔ p = «shimon-bar-yochai») := by
  refine ⟨by decide, ?_⟩
  by_cases h : p = «shimon-bar-yochai»
  · subst p
    simp [keep]
    decide
  · simp [keep,h]

end Talmud.GamlielAndTheAccompanyingLibations
