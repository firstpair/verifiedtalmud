import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 74b:12. Rabbi Yoḥanan’s reading counts seven seas and four rivers.
MODEL: Use the two textual lists as disjoint inventories without identifying modern places. Count entries already accounted for.
-/
namespace Talmud.WaterLists
open Catalog

def test (v : Person) (seas rivers missing : Nat) := v=«rabbi-yochanan-b-napacha» ∧ seas≤7 ∧ rivers≤4 ∧ seas+rivers+missing=11

theorem complete (s r : Nat) :
    test «rabbi-yochanan-b-napacha» s r 0 ↔ s=7 ∧ r=4 := by
  simp [test] at * <;> omega

theorem missingOne (s r : Nat) :
    test «rabbi-yochanan-b-napacha» s r 1 ↔ (s=6 ∧ r=4) ∨ (s=7 ∧ r=3) := by
  simp [test] at * <;> omega

end Talmud.WaterLists
