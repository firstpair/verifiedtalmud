import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 83b:4-5. The passage initially compares two opinions about the tithe requirement in a particular emergency.
MODEL: Test the proposed alignment on tithing only. Rabbi permits proceeding without a prior tithe while Rabbi Elazar son of Rabbi Shimon requires it. No conclusion on subsequent resolution or care.
-/
namespace Talmud.UrgentTitheComparison
open Catalog

def test (v : Person) (t : Prop) (n : Nat) := v=«rabi» ∨ v=«rabbi-elazar-b-shimon» ∧ (0<n → t)

theorem criterion (t : Prop) (n : Nat) :
    (test «rabi» t n ∧ ¬test «rabbi-elazar-b-shimon» t n) ↔ ¬t ∧ 0<n := by
  simp [test,«rabi»,«rabbi-elazar-b-shimon»] at * <;> grind

theorem boundary (t : Prop) (m n : Nat) :
    test «rabbi-elazar-b-shimon» t (m+n) ↔ test «rabbi-elazar-b-shimon» t m ∧ test «rabbi-elazar-b-shimon» t n := by
  simp [test,«rabi»,«rabbi-elazar-b-shimon»] at * <;> grind

end Talmud.UrgentTitheComparison
