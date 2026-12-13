import VerifiedTalmud.Catalog
/-! 3:3:1. CONTRAST Restrict to the three combinations mentioned in the final clause. -/
namespace Talmud.PassoverBone
open Catalog

def stated (pure breaks : Bool) := pure = true ∨ breaks = true
def liable (pure breaks : Bool) := pure && breaks

theorem exempt (p b : Bool) :
    (stated p b ∧ liable p b = false) ↔ p ≠ b := by
  cases p <;> cases b <;> unfold stated <;> decide

theorem distinction : liable true true ≠ liable true false ∧
    liable true false = liable false true := by decide

end Talmud.PassoverBone
