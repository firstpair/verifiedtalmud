import VerifiedTalmud.Catalog

namespace Talmud.UnraisedObjection
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 7:1:9.
MODELING: Reconstruct the silence argument in the discussion of Hisda’s report. The questioning voice remains anonymous. Separate availability of the objection from whether it would be voiced. -/

def link (differs : Prop) (wouldObject : Prop) :=  (differs → wouldObject)

def reliable (wouldObject : Prop) (objected : Prop) := wouldObject → objected

theorem silence (differs : Prop) (wouldObject : Prop) (objected : Prop) : link differs wouldObject → reliable wouldObject objected → ¬objected → ¬differs := by
  unfold link reliable at *
  grind

theorem costOfDisagreement (differs : Prop) (wouldObject : Prop) (objected : Prop) : link differs wouldObject → differs → ¬objected → wouldObject ∧ ¬reliable wouldObject objected := by
  unfold link reliable at *
  grind

end Talmud.UnraisedObjection
