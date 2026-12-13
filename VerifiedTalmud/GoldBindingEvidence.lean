import VerifiedTalmud.Catalog

namespace Talmud.GoldBindingEvidence
open Catalog

/- SOURCE: Sukkah 36b:8–9.
MODELING: Compare Rabbi Meir's appeal to the Jerusalem practice with the response that a native binding lay beneath the gold. Foreign means a functional binding of another species. Restrict to a single functional binding type. -/

def strict (p : Person) (native : Prop) (foreign : Prop) (valid : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (valid → native ∧ ¬foreign)

def practice (p : Person) (decorative : Prop) (valid : Prop) := p=«rabbi-meir» ∧ decorative ∧ valid

theorem whenEvidenceConflicts (native : Prop) (decorative : Prop) (foreign : Prop) (valid : Prop) : practice «rabbi-meir» decorative valid → (strict «rabbi-yehudah-b-ilai» native foreign valid ↔ native ∧ ¬foreign) := by
  unfold strict practice at *
  grind

theorem adornmentInsufficient  : practice «rabbi-meir» True True ∧ strict «rabbi-yehudah-b-ilai» True False True ∧ ¬strict «rabbi-yehudah-b-ilai» False True True := by
  unfold strict practice at *
  grind

end Talmud.GoldBindingEvidence
