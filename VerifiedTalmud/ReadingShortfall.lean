import VerifiedTalmud.Catalog

namespace Talmud.ReadingShortfall
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 4:3:2.
MODELING: Count verse units heard across three readings, awarding one extra unit for each repeat or successful split. Do not assign either solution to a specific member of the unnamed pair. Exceptions discussed separately. -/

def enough (p : Person) (base repeated split : Nat) :=
  p = «rav-huna» ∧ 10 ≤ base + repeated + split

theorem deficit (b r s : Nat) :
    enough «rav-huna» b r s ↔ 10 - b ≤ r+s := by
  simp [enough]
  <;> omega

theorem sunday (r s : Nat) (h : r+s ≤ 2) :
    enough «rav-huna» 8 r s ↔
      (r=0 ∧ s=2) ∨ (r=1 ∧ s=1) ∨ (r=2 ∧ s=0) := by
  rw [deficit]
  omega

theorem impossible (b r available : Nat) :
    (∃ n, n ≤ available ∧ enough «rav-huna» b r n) ↔
      10 ≤ b+r+available := by
  constructor
  · rintro ⟨n,h,k⟩
    exact Nat.le_trans k.2 (Nat.add_le_add_left h _)
  · exact fun h => ⟨available,Nat.le_refl _,rfl,h⟩

end Talmud.ReadingShortfall
