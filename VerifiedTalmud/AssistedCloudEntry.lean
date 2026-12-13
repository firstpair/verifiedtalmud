import VerifiedTalmud.Catalog

namespace Talmud.AssistedCloudEntry
open Catalog

/- SOURCE: Yoma 4b:9.
MODELING: Zerika and Eleazar appear in two versions of the transmission. Compare Moses’ inability to enter unaided with actual entry. -/

def events (p : Person) (entered : Prop) (alone : Prop) := p=«moses» ∧ entered ∧ ¬alone

def routes (entered : Prop) (alone : Prop) (assisted : Prop) := entered → alone ∨ assisted

theorem resolutionPremise (entered : Prop) (alone : Prop) (assisted : Prop) : events «moses» entered alone → routes entered alone assisted → assisted := by
  unfold events routes at *
  grind

theorem invalidIdentification (entered : Prop) (alone : Prop) : events «moses» entered alone → ¬(entered → alone) := by
  unfold events at *
  grind

end Talmud.AssistedCloudEntry
