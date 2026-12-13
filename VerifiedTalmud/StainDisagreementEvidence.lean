import VerifiedTalmud.Catalog

namespace Talmud.StainDisagreementEvidence
open Catalog

/- SOURCE: Niddah 59a:13–16.
MODELING: Distinguish Shmuel's choice of a position from an attempted proof by extending the examination-cloth rule to an ordinary stain. Assume the stated inference from deciding the law to an actual dispute. -/

def selection (p : Person) (ruling : Prop) (dispute : Prop) := p=«shmuel-(amora)» ∧ ruling ∧ (ruling → dispute)

def scopeLimit (cloth : Prop) (extended : Prop) := extended → cloth

theorem proofWithoutExtension (ruling : Prop) (dispute : Prop) (cloth : Prop) (extended : Prop) : selection «shmuel-(amora)» ruling dispute → scopeLimit cloth extended → ¬cloth → dispute ∧ ¬extended := by
  unfold selection scopeLimit at *
  grind

theorem separateEvidence (ruling : Prop) (dispute : Prop) (cloth : Prop) (extended : Prop) : scopeLimit cloth extended → (selection «shmuel-(amora)» ruling dispute ↔ ruling ∧ dispute) ∧ (¬dispute → ¬selection «shmuel-(amora)» ruling dispute) := by
  unfold selection scopeLimit at *
  grind

end Talmud.StainDisagreementEvidence
