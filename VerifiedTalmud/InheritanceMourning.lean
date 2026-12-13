import VerifiedTalmud.Catalog

namespace Talmud.InheritanceMourning
open Catalog
set_option autoImplicit false

/- Only the proposed prior impediment to the next son's inheritance. -/
def unblocked (speaker : Person) (survives mourned : Prop) :=
  speaker = «rava» ∧ ¬(survives ∧ mourned)

theorem possible_survival (s m : Prop) (h : ¬m) :
    unblocked «rava» s m ∧ unblocked «rava» (¬s) m := by
  simp [unblocked,h]

theorem what_would_suffice (s m : Prop) (h : m) :
    unblocked «rava» s m ↔ ¬s := by simp [unblocked,h]

theorem missing_premise (m : Prop) :
    (∀ s : Prop, unblocked «rava» s m → ¬s) ↔ m := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hm
    exact h True (possible_survival True m hm).1 trivial
  · exact fun h s => (what_would_suffice s m h).mp

end Talmud.InheritanceMourning
