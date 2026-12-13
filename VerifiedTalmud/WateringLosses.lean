import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 5:3:2. Judah directs depositing the poor’s share on the fence in both unequal cases.
MODEL: Compare explicit cases of the order test. Leave ties open.
-/
namespace Talmud.WateringLosses
open Catalog

def fence (v : Person) (own poor : Nat) :=
  v=«rabbi-yehudah-b-ilai» ∧ (own<poor ∨ poor<own)

theorem exchange (a b : Nat) :
    (fence «rabbi-yehudah-b-ilai» a b ∧ fence «rabbi-yehudah-b-ilai» b a) ↔ a≠b := by
  simp [fence]; omega

theorem compensation (a b c : Nat) (h : c≤b) :
    (a≤b ∧ a>b-c ∧ fence «rabbi-yehudah-b-ilai» a (b-c)) ↔ a≤b ∧ b-a<c := by
  simp [fence]; omega

end Talmud.WateringLosses
