import VerifiedTalmud.Catalog

namespace Talmud.SubstitutePriest
open Catalog
set_option autoImplicit false

def office (p : Person) (e d h c : Prop) := p=«rabbi-yose-b-chalafta» ∧ ((e → ¬h) ∧ (d → ¬c))

theorem blocked (e d h c : Prop) (x : office «rabbi-yose-b-chalafta» e d h c) (q : e ∧ d) : ¬h ∧ ¬c := by
  unfold office at *
  grind

theorem separate (e d : Prop) : (office «rabbi-yose-b-chalafta» e d True False ∨ office «rabbi-yose-b-chalafta» e d False True) ↔ ¬e ∨ ¬d := by
  unfold office at *
  grind

end Talmud.SubstitutePriest
