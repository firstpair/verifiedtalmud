import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 6a:8. Rabbi Ḥanina’s analogy uses two, four, eight and either twelve or sixteen drops.
MODEL: Compare the stated numbers only, without assuming a linear visual response.
-/
namespace Talmud.MilkGradations
open Catalog

def test (v : Person) (last : Nat) := v=«rabbi-chanina-b-chama» ∧ (last=12 ∨ last=16)

theorem ratio (d : Nat) (h : test «rabbi-chanina-b-chama» d) :
    8<d ∧ (d=2*8 ↔ d-8=8) := by
  simp [test] at * <;> omega

theorem identify (d t : Nat) (h : test «rabbi-chanina-b-chama» d) (k : t=2+4+8+d) :
    (t=26 ∨ t=30) ∧ (t=30 ↔ d=16) := by
  simp [test] at * <;> omega

end Talmud.MilkGradations
