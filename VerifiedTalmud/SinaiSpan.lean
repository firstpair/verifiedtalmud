import VerifiedTalmud.Catalog

namespace Talmud.SinaiSpan
open Catalog
set_option autoImplicit false

def days (p : Person) (b e s : Nat) := p=«rabbi-shimon-b-lakish» ∧ (b=6 ∧ b+e=s ∧ s=7)

theorem supplement (b e s : Nat) (h : days «rabbi-shimon-b-lakish» b e s) : e=1 ∧ s=b+1 := by
  unfold days at *
  grind

theorem double (b e s : Nat) (h : days «rabbi-shimon-b-lakish» b e s) : b+1+e>s ∧ s-e=b := by
  unfold days at *
  grind

end Talmud.SinaiSpan
