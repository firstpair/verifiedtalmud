import VerifiedTalmud.Catalog

namespace Talmud.LeadershipGap
open Catalog
set_option autoImplicit false

def leadership (p : Person) (q l c : Prop) := p=«rabbi-akiva» ∧ ((c ↔ q ∧ l))

theorem exception (q l c : Prop) (x : leadership «rabbi-akiva» q l c) (h : q) (e : ¬c) : ¬l ∧ leadership «rabbi-akiva» q True True := by
  unfold leadership at *
  grind

theorem decisive (q c : Prop) : (leadership «rabbi-akiva» q True c ∧ ¬leadership «rabbi-akiva» q False c) ↔ q ∧ c := by
  unfold leadership at *
  grind

end Talmud.LeadershipGap
