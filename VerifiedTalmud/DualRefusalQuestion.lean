import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 39b:5-6. The first derivation adds her own refusal to her father’s while the next asks for his basis in the second case.
MODEL: Test the two independent refusal grounds. For the second case represent the father’s ground as unresolved. Do not interpret absence of these grounds as consent.
-/
namespace Talmud.DualRefusalQuestion
open Catalog

def test (h f b : Prop) := h ∨ f ∧ b

theorem criterion (h f : Prop) :
    (test h f True ∧ ¬test h f False) ↔ f ∧ ¬h := by
  simp [test] at * <;> grind

theorem boundary (h f b : Prop) (q : test h f b) :
    (test h f (¬b) ↔ h) ∧ (¬h → f ∧ b) := by
  simp [test] at * <;> grind

end Talmud.DualRefusalQuestion
