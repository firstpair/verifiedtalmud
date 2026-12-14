import VerifiedTalmud.Catalog

namespace Talmud.RendingLayerSequence
open Catalog
set_option autoImplicit false

def procedure (p : Person) (i r o : Nat) := p=«rabbi-shimon-b-elazar» ∧ (i<r ∧ r<o)

theorem gap (i r o : Nat) (h : procedure «rabbi-shimon-b-elazar» i r o) : i+2≤o ∧ ¬procedure «rabbi-shimon-b-elazar» o r i := by
  unfold procedure at *
  grind

theorem minimal (i r o : Nat) (h : procedure «rabbi-shimon-b-elazar» i r o) (k : o=i+2) : r=i+1 ∧ r+1=o := by
  unfold procedure at *
  grind

end Talmud.RendingLayerSequence
