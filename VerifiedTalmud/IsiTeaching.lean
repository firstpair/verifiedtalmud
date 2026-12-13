import VerifiedTalmud.Catalog

namespace Talmud.IsiTeaching
open Catalog
set_option autoImplicit false

def usage (p : Person) (b m r : Prop) := p=«isi-b-hini» ∧ ((b → r) ∧ (m → ¬r))

theorem uniform (b m : Prop) : (∃ r, usage «isi-b-hini» b m r) ↔ ¬(b ∧ m) := by
  unfold usage
  constructor
  · rintro ⟨r,h⟩
    grind
  · intro h
    exact ⟨b,rfl,id,by grind⟩

theorem distinct : usage «isi-b-hini» True False True ∧ usage «isi-b-hini» False True False := by
  unfold usage at *
  grind

end Talmud.IsiTeaching
