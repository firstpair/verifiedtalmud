import VerifiedTalmud.Catalog

namespace Talmud.RenewalWindow
open Catalog
set_option autoImplicit false

def renew (p : Person) (t d e : Nat) := p=«rebbi-yose-b-rebbu-abun» ∧ (t<d ∧ e=t+d ∧ 0<d)

theorem last (t d e : Nat) (x : renew «rebbi-yose-b-rebbu-abun» t d e) : e<2*d ∧ (e+1=2*d ↔ t+1=d) := by
  unfold renew at *
  grind

theorem gain (t d e : Nat) (x : renew «rebbi-yose-b-rebbu-abun» t d e) : e-d=t ∧ d≤e ∧ (d<e ↔ 0<t) := by
  unfold renew at *
  grind

end Talmud.RenewalWindow
