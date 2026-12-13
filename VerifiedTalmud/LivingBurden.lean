import VerifiedTalmud.Catalog

namespace Talmud.LivingBurden
open Catalog
set_option autoImplicit false

/-! DISPUTE only the embedded Sabbath carrying comparison.
An occurrence is one independently assessed case, not a count
of offerings or an aggregation rule for a single act. -/
def casesLiable (p : Option Person) (alive dead : Nat) :=
  if p = some «rabbi-natan-habavli» then dead else alive+dead

theorem equal_totals (a d : Nat) :
    casesLiable none a d = casesLiable (some «rabbi-natan-habavli») a d ↔ a = 0 := by
  simp [casesLiable]

theorem recover_mix (total selected : Nat) :
    (∃ a d, casesLiable none a d = total ∧
      casesLiable (some «rabbi-natan-habavli») a d = selected) ↔ selected ≤ total := by
  change (∃ a d : Nat, a+d = total ∧ d = selected) ↔ selected ≤ total
  constructor
  · rintro ⟨a,d,k⟩
    omega
  · intro h
    exact ⟨total-selected,selected,by omega,rfl⟩

theorem unique_mix (a d x y : Nat)
    (h : casesLiable none a d = casesLiable none x y)
    (k : casesLiable (some «rabbi-natan-habavli») a d =
      casesLiable (some «rabbi-natan-habavli») x y) : a = x ∧ d = y := by
  simp [casesLiable] at h k
  omega

end Talmud.LivingBurden
