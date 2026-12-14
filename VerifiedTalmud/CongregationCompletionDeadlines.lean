import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 21b:2-3. Rav Huna measures completion before Modim, Rabbi Yehoshua ben Levi before Kedusha.
MODEL: Compare strict deadlines on the same clock. Add the time needed to finish to the latecomer’s start time.
-/
namespace Talmud.CongregationCompletionDeadlines
open Catalog

def test (v : Person) (s t m k : Nat) := (v=«rav-huna» ∧ s+t<m) ∨ (v=«rabbi-yehoshua-b-levi» ∧ s+t<k)

theorem criterion (s t m k : Nat) :
    test «rav-huna» s t m k ∧ ¬test «rabbi-yehoshua-b-levi» s t m k ↔ k≤s+t ∧ s+t<m := by
  simp [test,«rav-huna»,«rabbi-yehoshua-b-levi»] at * <;> grind

theorem boundary (s t m k x : Nat) (h : test «rabbi-yehoshua-b-levi» s t m k) (p : k≤m) :
    test «rav-huna» (s+x) t m k ∧ test «rabbi-yehoshua-b-levi» (s+x) t m k ↔ x<k-(s+t) := by
  simp [test,«rav-huna»,«rabbi-yehoshua-b-levi»] at * <;> grind

end Talmud.CongregationCompletionDeadlines
