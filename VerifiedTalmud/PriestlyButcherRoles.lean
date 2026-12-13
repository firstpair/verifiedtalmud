import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 132b:2-3. Rava distinguishes exempt ownership from a priest acting professionally as butcher.
MODEL: Compare an owner-side exemption with a proposed extension to the butcher’s own status. Assume an otherwise covered transaction, with e marking exempt ownership and b a priestly butcher.
-/
namespace Talmud.PriestlyButcherRoles
open Catalog

def test (v : Person) (u e b : Prop) := v=«rava» ∧ (¬e ∧ (u → ¬b))

theorem criterion (e b : Prop) :
    test «rava» False e b ∧ ¬test «rava» True e b ↔ ¬e ∧ b := by
  simp [test] at * <;> grind

theorem boundary (u b : Prop) :
    test «rava» u False b ∧ ¬test «rava» u True b ↔ ¬u ∨ ¬b := by
  simp [test] at * <;> grind

end Talmud.PriestlyButcherRoles
