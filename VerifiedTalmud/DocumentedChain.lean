import VerifiedTalmud.Catalog
/-! 41b:10–11. CONDITIONS Model the three one-year holders and Rav’s documentary requirement, without generalizing to other transactions. -/
namespace Talmud.DocumentedChain
open Catalog

def joins (p : Person) (a b c : Bool) := p = «rav» ∧ a = true ∧ b = true ∧ c = true

theorem adjacent (a b c : Bool) :
    joins «rav» a b c ↔ (a && b) = true ∧ (b && c) = true := by
  cases a <;> cases b <;> cases c <;> simp [joins]

theorem missing (b : Bool) : ¬joins «rav» true b true ↔ b = false := by
  cases b <;> simp [joins]

end Talmud.DocumentedChain
