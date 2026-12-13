import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 93b:3-4. Saul answers Doeg’s early praise of David by claiming parity for Jonathan. The last claim of universal agreement is absent even for Saul himself.
MODEL: Represent each person’s profile by the count of earlier qualities and a separate final quality. Do not infer whether Jonathan had that final quality.
-/
namespace Talmud.DoegFinalComparison
open Catalog

def test (v : Person) (earlier total : Nat) (universal : Prop) := (v=«king-saul» ∧ ¬universal ∨ v=«king-david» ∧ universal ∨ v=«jonathan1») ∧ (universal → total=earlier+1) ∧ (¬universal → total=earlier)

theorem criterion (e d j : Nat) (u : Prop) (h : test «king-david» e d True) (k : test «jonathan1» e j u) :
    j≤d ∧ (d=j ↔ u) := by
  by_cases hu : u <;> simp [test,«king-saul»,«king-david»,«jonathan1»,hu] at * <;> omega

theorem boundary (e f d s : Nat) (h : test «king-david» e d True) (k : test «king-saul» f s False) :
    d≤s ↔ e<f := by
  simp [test,«king-saul»,«king-david»,«jonathan1»] at * <;> grind

end Talmud.DoegFinalComparison
