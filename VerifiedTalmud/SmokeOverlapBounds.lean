import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 103b:15. Rabbi Nathan describes mingling smoke despite three mil between Gareb and Shiloh.
MODEL: Conditional geometric reconstruction, projecting reaches along the separation in half-mil units. No physical theory of smoke transport.
-/
namespace Talmud.SmokeOverlapBounds
open Catalog

def test (v : Person) (a b x : Nat) := v=«rabbi-natan-habavli» ∧ (x≤6 ∧ x≤a ∧ 6-x≤b)

theorem criterion (a b x : Nat) (q : test «rabbi-natan-habavli» a b x) :
    6≤a+b ∧ (3≤a ∨ 3≤b) := by
  simp [test] at * <;> grind

theorem boundary (a b x y : Nat) (q : test «rabbi-natan-habavli» a b x) (k : test «rabbi-natan-habavli» a b y) :
    y≤x+(a+b-6) := by
  simp [test] at * <;> grind

end Talmud.SmokeOverlapBounds
