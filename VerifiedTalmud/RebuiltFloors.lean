import VerifiedTalmud.Catalog

namespace Talmud.RebuiltFloors
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 10:3:1.
MODELING: Track only the described stages of rebuilding and reimbursement. Compare the anonymous ground-floor milestone with Judah’s completion of the upper structure and roof. Avoid deciding the parenthesized identification of the builder or a monetary rent rule. -/

def interval (p : Person) (ground roof repayment t : Nat) :=
  (if p = «rabbi-yehudah-b-ilai» then roof else ground) ≤ t ∧ t < repayment

theorem gap (g r p t : Nat) :
    ((g ≤ t ∧ t < p) ∧ ¬interval «rabbi-yehudah-b-ilai» g r p t)
      ↔ g ≤ t ∧ t < min r p := by
  simp [interval]
  <;> omega

theorem existsTime (g r p : Nat) :
    (∃ t, interval «rabbi-yehudah-b-ilai» g r p t) ↔ r < p := by
  simp only [interval,eq_self,ite_true]
  constructor
  · rintro ⟨_,_,_⟩
    omega
  · exact fun h => ⟨r, Nat.le_refl _,h⟩

theorem loss (g r p : Nat) (order : g ≤ r) :
    (p-g) - (p-r) = min r p - g := by
  omega

end Talmud.RebuiltFloors
