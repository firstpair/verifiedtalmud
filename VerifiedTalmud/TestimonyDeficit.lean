import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 37b:3. Shimon ben Shetah distinguishes compelling circumstantial belief from the required witnesses.
MODEL: Model only a necessary two-witness floor, never the sufficiency of testimony.
-/
namespace Talmud.TestimonyDeficit
open Catalog

def test (v : Person) (n : Nat) := v=«shimon-b-shetach» ∧ (2≤n)

theorem criterion (n k : Nat) (_h : ¬test «shimon-b-shetach» n) :
    test «shimon-b-shetach» (n+k) ↔ 2-n≤k := by
  simp [test] at * <;> grind

theorem boundary (n : Nat) :
    ¬test «shimon-b-shetach» n ∧ test «shimon-b-shetach» (n+1) ↔ n=1 := by
  simp [test] at * <;> grind

end Talmud.TestimonyDeficit
