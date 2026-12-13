import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 8:9:1-2. Yose ben Ḥanina distinguishes property already acquired from revenue accruing during the waiting period.
MODEL: Each unit is dated by its own accrual. Use a discrete first date in the new status.
-/
namespace Talmud.RevenueAccrual
open Catalog

def later (v : Person) (start accrued : Nat) :=
  v=«rabbi-yose-b-chanina» ∧ start≤accrued

theorem diverge (p r s : Nat) :
    ¬later «rabbi-yose-b-chanina» s p ∧ later «rabbi-yose-b-chanina» s r ↔ p<s ∧ s≤r := by
  simp [later]

theorem possible (p r : Nat) :
    (∃ s, ¬later «rabbi-yose-b-chanina» s p ∧ later «rabbi-yose-b-chanina» s r) ↔ p<r := by
  simp only [diverge]; constructor
  · rintro ⟨s,a,b⟩; omega
  · intro h; exact ⟨r,h,by omega⟩

end Talmud.RevenueAccrual
