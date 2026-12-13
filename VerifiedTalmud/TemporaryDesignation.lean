import VerifiedTalmud.Catalog

namespace Talmud.TemporaryDesignation
open Catalog

/- SOURCE: Sanhedrin 64a:19–20.
MODELING: Model only designation. Rava distinguishes a temporary designation from a permanent one. The ordering of the two tests follows the translation. -/

def temporaryDesignation (p : Person) (appointed : Prop) (permanent : Prop) := p=rava ∧ (appointed ∧ ¬(appointed ∧ permanent))

theorem criterion (appointed : Prop) (permanent : Prop) : temporaryDesignation rava appointed permanent ↔ appointed ∧ ¬permanent := by
  unfold temporaryDesignation at *
  grind

theorem consequence (appointed : Prop) (permanent : Prop) : ¬temporaryDesignation rava appointed permanent ↔ (appointed → permanent) := by
  unfold temporaryDesignation at *
  grind

end Talmud.TemporaryDesignation
