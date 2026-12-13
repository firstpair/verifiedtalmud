import VerifiedTalmud.Catalog
/-! 31b:4. Track shared grounds for uncertainty and the additional date defect identified by Rava. -/
namespace Talmud.UncertainInstruments
open Catalog

def doubt (p : Person) (divorce common date : Bool) := p = «rava» && (common || (divorce && date))


theorem strict (c d : Bool) :
    doubt «rava» true c d ≠ doubt «rava» false c d ↔ c = false ∧ d = true := by cases c <;> cases d <;> decide

theorem inclusion (c d e : Bool) (h : doubt «rava» false c d) :
    doubt «rava» true c e = true := by simp [doubt] at *; simp [h]

end Talmud.UncertainInstruments
