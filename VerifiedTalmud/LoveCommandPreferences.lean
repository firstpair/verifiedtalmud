import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 74a:15-16. Rabbi Eliezer explains why both soul and possessions are specified.
MODEL: Represent strict priorities by ordinal scores, leaving ties outside the two arguments. A pair of clauses covers a ranking when it explicitly includes the more valued object.
-/
namespace Talmud.LoveCommandPreferences
open Catalog

def test (v : Person) (s m : Prop) (x y : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ ((y<x → s) ∧ (x<y → m))

theorem criterion (s m : Prop) (x y : Nat) (h : x<y) :
    test «rabbi-eliezer-b-hyrcanus» s m x y ∧ test «rabbi-eliezer-b-hyrcanus» s m y x ↔ s ∧ m := by
  simp [test] at * <;> grind

theorem boundary (s m : Prop) :
    (∀ x y : Nat, test «rabbi-eliezer-b-hyrcanus» s m x y) ↔ test «rabbi-eliezer-b-hyrcanus» s m 0 1 ∧ test «rabbi-eliezer-b-hyrcanus» s m 1 0 := by
  constructor <;> intro h
  · exact ⟨h 0 1, h 1 0⟩
  · simp [test] at * <;> grind

end Talmud.LoveCommandPreferences
