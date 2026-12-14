import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 15a:21-23. The proposed stolen-land reading of Shmuel’s enhancement rule requires a distinct ground.
MODEL: Limit attention to the objection about recovering enhancement in excess of costs. Treat land held by the seller or formal undertaking as alternative answers.
-/
namespace Talmud.RobbedLandRecoveryRoutes
open Catalog

def test (v : Person) (l q : Prop) (c e : Nat) := v=«shmuel-(amora)» ∧ ((c<e → l ∨ q))

theorem criterion (l q : Prop) (c e : Nat) (h : test «shmuel-(amora)» l q c e) (p : ¬l) :
    (c<e → q) ∧ (¬q → e≤c) := by
  simp [test] at * <;> grind

theorem boundary (l q : Prop) (c e : Nat) :
    test «shmuel-(amora)» l q c e ∧ ¬test «shmuel-(amora)» False False c e ↔ c<e ∧ (l ∨ q) := by
  simp [test] at * <;> grind

end Talmud.RobbedLandRecoveryRoutes
