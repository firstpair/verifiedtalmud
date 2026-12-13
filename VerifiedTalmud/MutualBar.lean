import VerifiedTalmud.Catalog

namespace Talmud.MutualBar
open Catalog
set_option autoImplicit false

/- An analogy's applicability is distinct from its disputed premise. -/
def analogy (p : Person) (animal resident : Prop) :=
  p = «rabbi-eliezer-b-yaakov-(i)» ∧ (animal ↔ resident)

theorem incompatibility (a r : Prop)
    (h : analogy «rabbi-eliezer-b-yaakov-(i)» a r) :
    (¬a ∧ r) ∨ (a ∧ ¬r) → False := by
  unfold analogy at h
  grind

theorem premise_needed (r : Prop) :
    (∃ a : Prop, analogy «rabbi-eliezer-b-yaakov-(i)» a r ∧ ¬a) ↔ ¬r := by
  constructor
  · rintro ⟨a,⟨_,h⟩,e⟩
    exact fun hr => e (h.mpr hr)
  · intro h
    exact ⟨r,⟨rfl,Iff.rfl⟩,h⟩

end Talmud.MutualBar
