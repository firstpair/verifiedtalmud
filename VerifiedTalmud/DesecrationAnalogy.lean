import VerifiedTalmud.Catalog

namespace Talmud.DesecrationAnalogy
open Catalog
set_option autoImplicit false

def matchScore (p : Person) (b c t : Nat) := p=«rabi» ∧ (0<b ∧ 0<c ∧ t=b+c)

theorem dominance (b c t : Nat) (x : matchScore «rabi» b c t) : b<t ∧ c<t := by
  unfold matchScore at *
  grind

theorem margin (b c t : Nat) (x : matchScore «rabi» b c t) : t-max b c=min b c := by
  unfold matchScore at *
  grind

end Talmud.DesecrationAnalogy
