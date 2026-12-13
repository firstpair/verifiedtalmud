import VerifiedTalmud.Catalog

namespace Talmud.ScribeInstruction
open Catalog

/- SOURCE: Gittin 67a:13–14.
MODELING: Evaluate the specified two-person instruction either prospectively or for validity after the fact. The split concerns only the former. -/

def allowed (p : Person) (prospective : Prop) := p=«rabbah-bar-bar-chanah» ∨ p=«rav-sheshet» ∨ p=«rav-yosef-b-chiyya» ∨ ((p=«rav-chisda» ∨ p=«rav-nachman-b-yaakov» ∨ p=«rabbah-b-nachmani») ∧ ¬prospective)

theorem firstPairDiagnostic (prospective : Prop) : allowed «rabbah-bar-bar-chanah» prospective ∧ ¬allowed «rav-chisda» prospective ↔ prospective := by
  unfold allowed
  by_cases h : prospective
  · rw [eq_true h]
    decide
  · rw [eq_false h]
    decide

theorem parallelPairs (prospective : Prop) : allowed «rav-nachman-b-yaakov» prospective ∧ allowed «rabbah-b-nachmani» prospective ↔ (allowed «rav-nachman-b-yaakov» prospective ↔ allowed «rav-sheshet» prospective) ∧ (allowed «rabbah-b-nachmani» prospective ↔ allowed «rav-yosef-b-chiyya» prospective) := by
  unfold allowed
  by_cases h : prospective
  · rw [eq_true h]
    decide
  · rw [eq_false h]
    decide

end Talmud.ScribeInstruction
