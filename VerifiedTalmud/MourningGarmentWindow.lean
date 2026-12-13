import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 20b:6-8. Rabbi Zeira distinguishes parents from the other five relatives for a garment obtained late.
MODEL: Count days from one. Include the additional act for parental honor without extending the underlying seven-day period.
-/
namespace Talmud.MourningGarmentWindow
open Catalog

def test (v : Person) (p : Prop) (d : Nat) := v=«rav-zera» ∧ (0<d ∧ (d≤7 ∨ p))

theorem criterion (d : Nat) :
    test «rav-zera» True d ∧ ¬test «rav-zera» False d ↔ 7<d := by
  simp [test] at * <;> grind

theorem boundary (d e : Nat) (h : test «rav-zera» False d) :
    test «rav-zera» True (d+e) ∧ (¬test «rav-zera» False (d+e) ↔ 7-d<e) := by
  simp [test] at * <;> grind

end Talmud.MourningGarmentWindow
