import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 6b:3. The objection cites Rabbi Meir on Akko and argues that even a distance objection need not extend to nearer Kefar Sisai.
MODEL: Assume a hypothetical inclusive distance cutoff c for towns otherwise eligible. This tests only the logic of the comparison. The text supplies no numerical radius.
-/
namespace Talmud.SisaiDistanceArgument
open Catalog

def test (v : Person) (s a c : Nat) := v=«rabbi-meir» ∧ (s<a ∧ s≤c)

theorem criterion (s a c : Nat) (q : s<a) (h : a≤c) :
    test «rabbi-meir» s a c ∧ s<c := by
  simp [test] at * <;> grind

theorem boundary (s a c : Nat) :
    test «rabbi-meir» s a c ∧ ¬(a≤c) ↔ s≤c ∧ c<a := by
  simp [test] at * <;> grind

end Talmud.SisaiDistanceArgument
