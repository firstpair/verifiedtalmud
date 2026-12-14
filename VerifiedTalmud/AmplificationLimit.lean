import VerifiedTalmud.Catalog

namespace Talmud.AmplificationLimit
open Catalog

/- SOURCE: Chullin 74b:15.
MODELING: Treat the objection about the sheep analogy as requiring it to exclude some possibility. No names are attached because both speakers are supplied in translation. -/

def extension (universal : Prop) (exception : Prop) := universal → ¬exception

def analogy (exception : Prop) (meaningful : Prop) := meaningful → exception

theorem incompatibleReadings (universal : Prop) (exception : Prop) (meaningful : Prop) : extension universal exception → analogy exception meaningful → meaningful → ¬universal := by
  unfold extension analogy at *
  grind

theorem reconciliation (universal : Prop) (meaningful : Prop) : (∃ e : Prop, extension universal e ∧ analogy e meaningful) ↔ ¬universal ∨ ¬meaningful := by
  unfold extension analogy
  constructor
  · grind
  · intro h; exact ⟨meaningful, by grind⟩

end Talmud.AmplificationLimit
