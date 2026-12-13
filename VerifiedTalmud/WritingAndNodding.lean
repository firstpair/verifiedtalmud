import VerifiedTalmud.Catalog

namespace Talmud.WritingAndNodding
open Catalog

/- SOURCE: Gittin 71a:2–3.
MODELING: Compare Rav's written communication case with the hearing but nonspeaking case checked three times. Correct counts successful checks out of three. Compare coverage of evidence only. -/

def written (p : Person) (hears : Prop) (speaks : Prop) (writes : Prop) := p=rav ∧ ¬hears ∧ ¬speaks ∧ writes

def tested (correct : Nat) (hears : Prop) (speaks : Prop) := hears ∧ ¬speaks ∧ correct=3

theorem differentEvidence (correct : Nat) (hears : Prop) (speaks : Prop) (writes : Prop) : written rav hears speaks writes → correct=3 → ¬tested correct hears speaks ∧ ¬hears := by
  unfold written tested at *
  grind

theorem changeOfCategory (correct : Nat) (hears : Prop) (speaks : Prop) (writes : Prop) : ¬speaks → writes → correct=3 → ((written rav hears speaks writes ∨ tested correct hears speaks) ∧ ¬(written rav hears speaks writes ∧ tested correct hears speaks) ∧ (tested correct hears speaks ↔ hears)) := by
  unfold written tested at *
  grind

end Talmud.WritingAndNodding
