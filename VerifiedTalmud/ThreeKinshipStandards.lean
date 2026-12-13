import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 4:15:2. Rabbi Akiva, Shimon of Timna and Rabbi Yehoshua distinguish three standards for disqualified lineage.
MODEL: Use nested classes after removing express exceptions. Counts are disjoint by strongest applicable category.
-/
namespace Talmud.ThreeKinshipStandards
open Catalog

def test (v : Person) (simple heavenly judicial total : Nat) := (v=«rabbi-akiva» ∧ total=simple+heavenly+judicial) ∨ (v=«shimon-hatimni» ∧ total=heavenly+judicial) ∨ (v=«rabbi-yehoshua-b-hananyah» ∧ total=judicial)

theorem criterion (s h j a b c : Nat) (x : test «rabbi-akiva» s h j a) (y : test «shimon-hatimni» s h j b) (z : test «rabbi-yehoshua-b-hananyah» s h j c) :
    a-b=s ∧ b-c=h ∧ a≥b ∧ b≥c := by
  simp [test,«rabbi-akiva»,«shimon-hatimni»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (s h j a b c : Nat) (x : test «rabbi-akiva» s h j a) (y : test «shimon-hatimni» s h j b) (z : test «rabbi-yehoshua-b-hananyah» s h j c) :
    a=c ↔ s+h=0 ∧ a=b := by
  simp [test,«rabbi-akiva»,«shimon-hatimni»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.ThreeKinshipStandards
