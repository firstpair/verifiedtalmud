import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 10:7:2. Rabbi Yoḥanan challenges Reish Lakish with the count of sin offerings. The answer invokes its application even to a burnt offering.
MODEL: Compare the objection and reply. Count additions to a list of five, distinguishing rules specific to sin offerings from rules shared with other offerings.
-/
namespace Talmud.TownSanctaCount
open Catalog

def test (v : Person) (specific shared tally : Nat) := (v=«rabbi-yochanan-b-napacha» ∧ tally=5+specific+shared) ∨ (v=«rabbi-shimon-b-lakish» ∧ tally=5+specific)

theorem criterion (s h a b : Nat) (x : test «rabbi-yochanan-b-napacha» s h a) (y : test «rabbi-shimon-b-lakish» s h b) :
    a-b=h ∧ (a=b ↔ h=0) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (s h : Nat) :
    test «rabbi-yochanan-b-napacha» s h 6 ∧ test «rabbi-shimon-b-lakish» s h 5 ↔ s=0 ∧ h=1 := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.TownSanctaCount
