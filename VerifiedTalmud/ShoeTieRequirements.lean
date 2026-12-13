import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 12:1:11. Zeira shows a fastening secure for walking and Ḥanania son of Hillel requires release with one hand.
MODEL: Use an ordered fastening scale with assumed minimum walking security and maximum one-handed release. No physical thresholds are supplied.
-/
namespace Talmud.ShoeTieRequirements
open Catalog

def test (v : Person) (low high tension : Nat) := v=«rav-zera» ∧ low≤tension ∨ v=«rebbi-hananiah-b-rebbi-hillel» ∧ tension≤high

theorem criterion (l h : Nat) :
    (∃ t, test «rav-zera» l h t ∧ test «rebbi-hananiah-b-rebbi-hillel» l h t) ↔ l≤h := by
  constructor
  · rintro ⟨t,a,b⟩
    simp [test,«rav-zera»,«rebbi-hananiah-b-rebbi-hillel»] at * <;> omega
  · intro k
    exact ⟨l, by simp [test,«rav-zera»,«rebbi-hananiah-b-rebbi-hillel»], by simp [test,«rav-zera»,«rebbi-hananiah-b-rebbi-hillel»,k]⟩

theorem boundary (l h t k : Nat) (_h : test «rav-zera» l h t) (_j : test «rebbi-hananiah-b-rebbi-hillel» l h t) :
    test «rav-zera» l h (t-k) ∧ test «rebbi-hananiah-b-rebbi-hillel» l h (t+k) ↔ (t-k≥l ∧ k≤h-t) := by
  simp [test,«rav-zera»,«rebbi-hananiah-b-rebbi-hillel»] at * <;> grind

end Talmud.ShoeTieRequirements
