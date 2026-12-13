import VerifiedTalmud.Catalog
/-! 103a:2–4. Model the material issue only, under Abaye’s harmonization of the two clauses. -/
namespace Talmud.CoveredProsthesis
open Catalog

inductive Item where | prosthesis | stocking deriving DecidableEq
def fits (p : Person) (i : Item) (leather : Bool) : Prop :=
  p = «abaye» ∧ ((i = .prosthesis ∧ leather = true) ∨ (i = .stocking ∧ leather = true))
theorem pair (a b : Bool) : (fits «abaye» .prosthesis a ∧ ¬ fits «abaye» .stocking b) ↔
    a = true ∧ b = false := by cases a <;> cases b <;> simp [fits]
theorem uniform (a : Bool) : ¬ (fits «abaye» .prosthesis a ∧ ¬ fits «abaye» .stocking a) := by
  rw [pair]; simp

end Talmud.CoveredProsthesis
