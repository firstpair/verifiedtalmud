import VerifiedTalmud.Catalog

namespace Talmud.IncensePartners
open Catalog
set_option autoImplicit false

/- Distinct recipients per service. Separate roles may overlap across services. -/
def roster (p : Person) (rounds both total : Nat) :=
  p = «rabbi-chanina-b-chama» ∧ both ≤ rounds ∧ total + both = 2*rounds ∧
  (0 < rounds → 2 ≤ total)

theorem bounds (n b t : Nat) (h : roster «rabbi-chanina-b-chama» n b t) :
    n ≤ t ∧ t ≤ 2*n ∧ (t = 2*n ↔ b = 0) := by
  unfold roster at h
  omega

theorem two_rounds :
    roster «rabbi-chanina-b-chama» 2 2 2 ∧ roster «rabbi-chanina-b-chama» 2 0 4 := by
  simp [roster]

end Talmud.IncensePartners
