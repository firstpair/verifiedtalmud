import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 100a:7. Above ten handbreadths Meir applies constructive enlargement of a small opening and the Sages reject it.
MODEL: Adopt the English four-handbreadth dimension and model available enlargement as a parameter. Hold other conditions fixed.
-/
namespace Talmud.WallOpeningCompletion
open Catalog

def test (v : Person) (sages : Prop) (actual available : Nat) := v=«rabbi-meir» ∧ actual>0 ∧ (4≤actual ∨ ¬sages ∧ 4≤actual+available)

theorem criterion (a c : Nat) :
    test «rabbi-meir» False a c ∧ ¬test «rabbi-meir» True a c ↔ 0<a ∧ a<4 ∧ 4-a≤c := by
  simp [test] at * <;> grind

theorem boundary (a c : Nat) (_h : test «rabbi-meir» False a c) (_k : ¬test «rabbi-meir» True a c) (x : Nat) (_n : x≤c) :
    test «rabbi-meir» True (a+x) (c-x) ↔ 4-a≤x := by
  simp [test] at * <;> grind

end Talmud.WallOpeningCompletion
