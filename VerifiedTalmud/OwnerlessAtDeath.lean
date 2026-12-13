import VerifiedTalmud.Catalog

namespace Talmud.OwnerlessAtDeath
open Catalog

/- SOURCE: Gittin 39a:16–19.
MODELING: Test the proposed extension of Rav Nahman's account of Ulla to death following renunciation. At death take absence of inheritance as sufficient for document-free release only in that proposed extension. Encode Amemar's difficulty as the outstanding obstacle of a needed document. No resolution asserted. -/

def extension (p : Person) (inherited : Prop) (documentNeeded : Prop) := p=«rav-nachman-b-yaakov» ∧ (¬inherited → ¬documentNeeded)

def obstacle (p : Person) (renounced : Prop) (documentNeeded : Prop) := p=«amemar» ∧ (renounced → documentNeeded)

def noSuccession (inherited : Prop) (renounced : Prop) := renounced → ¬inherited

theorem exactConflict (inherited : Prop) (renounced : Prop) (documentNeeded : Prop) : renounced → obstacle «amemar» renounced documentNeeded → (extension «rav-nachman-b-yaakov» inherited documentNeeded ↔ inherited) := by
  unfold extension obstacle at *
  grind

theorem outstandingQuestion (inherited : Prop) (renounced : Prop) (documentNeeded : Prop) : renounced → extension «rav-nachman-b-yaakov» inherited documentNeeded → noSuccession inherited renounced → ¬documentNeeded ∧ ¬obstacle «amemar» renounced documentNeeded := by
  unfold extension obstacle noSuccession at *
  grind

end Talmud.OwnerlessAtDeath
