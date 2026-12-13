import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 116a:8. Yose distinguishes divine names in the weekday treatment of these scrolls while Tarfon’s declaration does not preserve them separately.
MODEL: Count only names reserved for separate burial. Assume each recorded occurrence can be counted individually.
-/
namespace Talmud.TextNameSeparation
open Catalog

def test (v : Person) (names reserved : Nat) := v=«rabbi-yose-b-chalafta» ∧ reserved=names ∨ v=«rabbi-tarfon» ∧ reserved=0

theorem criterion (n r : Nat) :
    test «rabbi-yose-b-chalafta» n r ∧ test «rabbi-tarfon» n r ↔ n=0 ∧ r=0 := by
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-tarfon»] at * <;> grind

theorem boundary (n a b : Nat) (_h : test «rabbi-yose-b-chalafta» n a) (_k : test «rabbi-tarfon» n b) :
    a-b=n ∧ (a>b ↔ 0<n) := by
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-tarfon»] at * <;> grind

end Talmud.TextNameSeparation
