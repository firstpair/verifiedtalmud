import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 8:1:3. Rabbi Jeremiah asks whether the earlier pain is compensated separately after a second injury.
MODEL: Hold the later assessment fixed and compare addition with absorption, leaving the legal question open.
-/
namespace Talmud.SuccessivePainClaims
open Catalog

def test (v : Person) (s : Prop) (a b t : Nat) := v=«rabbi-yirmeyah» ∧ ((s → t=a+b) ∧ (¬s → t=b))

theorem criterion (a b t : Nat) :
    test «rabbi-yirmeyah» True a b t ∧ test «rabbi-yirmeyah» False a b t ↔ a=0 ∧ t=b := by
  simp [test] at * <;> grind

theorem boundary (a b x y : Nat) (h : test «rabbi-yirmeyah» True a b x) (q : test «rabbi-yirmeyah» False a b y) :
    x-y=a ∧ (2*y<x ↔ b<a) := by
  simp [test] at * <;> grind

end Talmud.SuccessivePainClaims
