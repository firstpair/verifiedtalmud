import VerifiedTalmud.Catalog

namespace Talmud.FrequencyQualifier
open Catalog

/- SOURCE: Niddah 13a:1–3.
MODELING: Represent only the grammatical scope of the frequency qualifier. First class denotes the first category named by the Mishnah. Applies means that category's evaluation applies. -/

def both (frequent : Prop) (applies : Prop) := applies ↔ frequent

def firstOnly (frequent : Prop) (firstClass : Prop) (applies : Prop) := applies ↔ (¬firstClass ∨ frequent)

theorem discriminatingInstance (frequent : Prop) (firstClass : Prop) (applies : Prop) : ¬(both frequent applies ↔ firstOnly frequent firstClass applies) ↔ ¬firstClass ∧ ¬frequent := by
  unfold both firstOnly at *
  grind

theorem linguisticEvidence (frequent : Prop) (firstClass : Prop) (applies : Prop) : firstOnly frequent firstClass applies → ∀ a : Prop, firstOnly (¬frequent) firstClass a → (¬(a ↔ applies) ↔ firstClass) := by
  unfold firstOnly at *
  grind

end Talmud.FrequencyQualifier
