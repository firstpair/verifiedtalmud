import VerifiedTalmud.Catalog

namespace Talmud.OilAlternatives
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 11:4:7.
MODELING: Abun bar Hiyya considers opposed classifications of the oil residue. Isolate the stated deficit and excess objections before the alternate report. -/

def errorCase (p : Person) (required returned : Prop) :=
 p=«rebbi-abun-b-rebbi-hiyya» ∧ ((required ∧ ¬returned) ∨ (¬required ∧ returned))

theorem risk (r : Prop) : errorCase «rebbi-abun-b-rebbi-hiyya» True r ∨ errorCase «rebbi-abun-b-rebbi-hiyya» False r := by
  unfold errorCase at *
  grind

theorem uniqueRule (r a b : Prop) (h : ¬errorCase «rebbi-abun-b-rebbi-hiyya» a r) (k : ¬errorCase «rebbi-abun-b-rebbi-hiyya» b r) : a ↔ b := by
  unfold errorCase at *
  grind

end Talmud.OilAlternatives
