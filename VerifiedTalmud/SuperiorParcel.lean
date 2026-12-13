import VerifiedTalmud.Catalog

namespace Talmud.SuperiorParcel
open Catalog
set_option autoImplicit false

def prefer (p : Person) (a b c : Nat) := p=«rav-sheshet» ∧ a<b ∧ b<c

theorem compare (a b c : Nat) (x : prefer «rav-sheshet» a b c) : 3*a<a+b+c ∧ a+b+c<3*c := by
  unfold prefer at *
  grind

theorem asymmetry (a b c : Nat) (x : prefer «rav-sheshet» a b c) : (3*c-(a+b+c)=(a+b+c)-3*a ↔ c-b=b-a) := by
  unfold prefer at *
  grind

end Talmud.SuperiorParcel
