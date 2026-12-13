import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 6:2:5. Zeira answers that plants bend into vineyard airspace, challenging the inference that the slope belongs to the lower plot.
MODEL: Treat territorial assignment and encroachment as alternative explanations. Model encroachment as reach exceeding clearance, leaving exact contact outside.
-/
namespace Talmud.TerraceBendingInference
open Catalog

def test (v : Person) (lower : Prop) (reach clearance : Nat) := v=«rav-zera» ∧ (lower ∨ clearance<reach)

theorem criterion (r c : Nat) :
    (∀ l : Prop, test «rav-zera» l r c → l) ↔ r≤c := by
  constructor
  · intro h
    have := h False
    simp [test] at this <;> omega
  · intro h l k
    simp [test] at * <;> grind

theorem boundary (r c k : Nat) (_h : test «rav-zera» False r c) :
    ¬test «rav-zera» False r (c+k) ↔ r-c≤k := by
  simp [test] at * <;> grind

end Talmud.TerraceBendingInference
