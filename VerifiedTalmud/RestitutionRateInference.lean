import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 8:3:4. Rabbi Yoḥanan contrasts double payment with the fourfold or fivefold cases.
MODEL: Use positive principal in common units and assume the qualifying conditions separately. Leave the later evidence and sequencing issues open.
-/
namespace Talmud.RestitutionRateInference
open Catalog

def test (v : Person) (s : Prop) (x p : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (0<x ∧ ((¬s ∧ p=2*x) ∨ (s ∧ (p=4*x ∨ p=5*x))))

theorem criterion (x d p : Nat) (h : test «rabbi-yochanan-b-napacha» False x d) (k : test «rabbi-yochanan-b-napacha» True x p) :
    p=2*d ∨ 2*p=5*d := by
  simp [test] at * <;> grind

theorem boundary (x d p : Nat) (h : test «rabbi-yochanan-b-napacha» False x d) (k : test «rabbi-yochanan-b-napacha» True x p) :
    p>2*d ↔ p=5*x := by
  simp [test] at * <;> grind

end Talmud.RestitutionRateInference
