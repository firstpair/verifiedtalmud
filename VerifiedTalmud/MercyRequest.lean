import VerifiedTalmud.Catalog

namespace Talmud.MercyRequest
open Catalog
set_option autoImplicit false

/- Payment alone does not replace a request. Rav's second approach
   is distinguished from a guarantee of pardon. -/
def caseFits (via : Person) (asks received mediated pardoned : Prop) :=
  via = «rav» ∧ (pardoned → asks) ∧ (asks ∧ ¬received → mediated)

theorem consequence (a r m f : Prop) (h : caseFits «rav» a r m f) :
    f → r ∨ m := by
  unfold caseFits at h
  grind

theorem no_guarantee (f : Prop) : caseFits «rav» True False True f := by
  simp [caseFits]

theorem observed (r m f : Prop) :
    (∃ a, caseFits «rav» a r m f) ↔ (f → r ∨ m) := by
  constructor
  · rintro ⟨a,h⟩
    exact consequence _ _ _ _ h
  · intro h
    exact ⟨f,rfl,id,fun x => (h x.1).resolve_left x.2⟩

end Talmud.MercyRequest
