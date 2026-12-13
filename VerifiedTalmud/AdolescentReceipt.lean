import VerifiedTalmud.Catalog

namespace Talmud.AdolescentReceipt
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 6:2:1.
MODELING: Compare permissible recipients for a betrothed adolescent, assuming she can safeguard the document. Distinguish from minor agency. Witness counts below concern the separate instruction and receipt stages and count a shared witness once. -/

def route (p : Option Person) (self father : Prop) :=
  father ∨ (p=none ∧ self)

theorem conflict (s f : Prop) :
    (route none s f ∧ ¬route (some «rabbi-yehudah-b-ilai») s f) ↔ s ∧ ¬f := by
  simp [route]
  grind

theorem priority (s f : Prop) :
    (∀ p, route p s f) ↔ route (some «rabbi-yehudah-b-ilai») s f := by
  constructor
  · intro h
    exact h _
  · simp [route]
    grind

theorem witnesses (firstOnly secondOnly both : Nat)
    (x : firstOnly+both=2) (y : secondOnly+both=2) :
    firstOnly=secondOnly ∧
    (firstOnly+secondOnly+both=3 ↔ both=1) ∧
    (firstOnly+secondOnly+both=2 ↔ both=2) := by
  omega

end Talmud.AdolescentReceipt
