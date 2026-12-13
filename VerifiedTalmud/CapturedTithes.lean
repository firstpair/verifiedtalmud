import VerifiedTalmud.Catalog

namespace Talmud.CapturedTithes
open Catalog

/- SOURCE: Makkot 20a:5–7.
MODELING: Consider completed produce that passed through Jerusalem. Distinguish legal equivalence for other purposes from actual separation for the rabbinic rule against redemption. -/

def decree (p : Person) (separated blocked : Prop) :=
  p = «rabbah-b-nachmani» ∧ (blocked ↔ separated)

theorem overextension (equivalent blocked : Prop)
    (r : decree «rabbah-b-nachmani» False blocked) :
    (equivalent → blocked) ↔ ¬ equivalent := by
  exact ⟨fun f he => r.2.mp (f he),fun h he => False.elim (h he)⟩

theorem independent (equivalent : Prop) :
    (∃ blocked : Prop, decree «rabbah-b-nachmani» False blocked ∧
      (blocked ↔ equivalent)) ↔ ¬ equivalent := by
  constructor
  · rintro ⟨_,d,e⟩
    exact (overextension _ _ d).mp e.mpr
  · exact fun h => ⟨False,⟨rfl,Iff.rfl⟩,False.elim,h⟩

end Talmud.CapturedTithes
