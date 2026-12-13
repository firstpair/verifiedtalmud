import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 11b:8-11. Rabbi’s graduated use of five alley segments is contrasted with Rabbi Shimon ben Elazar’s shared use.
MODEL: Index both residents and adjacent segments one to five, outermost first. Extend the stated graduated pattern across the intervening courtyards.
-/
namespace Talmud.FiveCourtyardRights
open Catalog

def test (v : Person) (i j : Nat) := 1≤i ∧ i≤5 ∧ 1≤j ∧ j≤5 ∧ (v=«rabi» ∧ j≤i ∨ v=«rabbi-shimon-b-elazar»)

theorem criterion (i j : Nat) (q : test «rabbi-shimon-b-elazar» i j) :
    test «rabi» i j ∧ test «rabi» j i ↔ i=j := by
  simp [test,«rabi»,«rabbi-shimon-b-elazar»] at * <;> grind

theorem boundary (i j : Nat) (q : test «rabbi-shimon-b-elazar» i j) :
    ¬test «rabi» i j ↔ test «rabi» j i ∧ i≠j := by
  simp [test,«rabi»,«rabbi-shimon-b-elazar»] at * <;> grind

end Talmud.FiveCourtyardRights
