import VerifiedTalmud.Catalog

namespace Talmud.AgencyInterval
open Catalog
set_option autoImplicit false

def timeline (p : Person) (a d t : Nat) := p=«shmuel-(amora)» ∧ (a<d ∧ d≤t)

theorem order (a d t : Nat) (x : timeline «shmuel-(amora)» a d t) : a<t ∧ ¬timeline «shmuel-(amora)» t d a := by
  unfold timeline at *
  grind

theorem narrow (a d t : Nat) (x : timeline «shmuel-(amora)» a d t) (k : t=a+1) : d=t := by
  unfold timeline at *
  grind

end Talmud.AgencyInterval
