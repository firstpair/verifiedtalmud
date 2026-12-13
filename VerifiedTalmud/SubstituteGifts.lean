import VerifiedTalmud.Catalog

namespace Talmud.SubstituteGifts
open Catalog
set_option autoImplicit false

def substitute (p : Person) (r g e : Prop) := p=«rabbi-yose-b-chalafta» ∧ ((r → e) ∧ (e → g))

theorem require (r g e : Prop) (x : substitute «rabbi-yose-b-chalafta» r g e) (q : ¬g) : ¬r ∧ ¬e := by
  unfold substitute at *
  grind

theorem distinction (r g : Prop) : (substitute «rabbi-yose-b-chalafta» r g True ∧ substitute «rabbi-yose-b-chalafta» r g False) ↔ ¬r ∧ g := by
  unfold substitute at *
  grind

end Talmud.SubstituteGifts
