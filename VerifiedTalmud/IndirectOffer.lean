import VerifiedTalmud.Catalog

namespace Talmud.IndirectOffer
open Catalog
set_option autoImplicit false

/- Only the evidential argument. The bridging premise below is deliberately
    stronger than the mere fact that a crier was sent. -/
def incident (speaker : Person) (ordinary danger : Prop) :=
  speaker = «rabbi-ammi» ∧ (ordinary ∨ danger)

theorem exceptional_case (d : Prop) :
    (∀ o : Prop, incident «rabbi-ammi» o d → o) ↔ ¬d := by
  constructor
  · exact fun h hd => h False ⟨rfl,.inr hd⟩
  · exact fun h _ a => a.2.resolve_right h

theorem reply (o d personally : Prop) (h : incident «rabbi-ammi» o d)
    (bridge : d → personally) (absence : ¬personally) : o :=
  (exceptional_case d).mpr (fun hd => absence (bridge hd)) o h

theorem permission_insufficient :
    ∃ o d personally : Prop, incident «rabbi-ammi» o d ∧
      (d → personally) ∧ ¬o :=
  ⟨False,True,True,⟨rfl,.inr trivial⟩,fun h => h,id⟩

end Talmud.IndirectOffer
