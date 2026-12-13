import VerifiedTalmud.Catalog

namespace Talmud.SieveRest
open Catalog

/- SOURCE: Jerusalem Maasrot 1:4:7.
MODELING: Model two explanations for the unfinished state of
produce. Wind, removal of lees and clarification are different
processes. Treat the first explanation as missing a process specific
to the product, and the second as missing rest. -/

def unfinished (source : Person) (processed rested : Prop) :=
  (source = «rav-chisda» ∧ ¬ processed) ∨
  (source = «rabbi-ila-jerusalem» ∧ ¬ rested)

theorem agree (p r : Prop) :
    (unfinished «rav-chisda» p r ↔ unfinished «rabbi-ila-jerusalem» p r) ↔ (p ↔ r) := by
  simp [unfinished,«rav-chisda»,«rabbi-ila-jerusalem»]
  grind

theorem intervention (p r : Prop) :
    (unfinished «rav-chisda» p r ∧ ¬ unfinished «rabbi-ila-jerusalem» p r) ↔
      ¬ p ∧ r := by
  simp [unfinished,«rav-chisda»,«rabbi-ila-jerusalem»]

theorem sameEvidence {I : Type} (p r : I → Prop) :
    (∀ i, unfinished «rav-chisda» (p i) (r i) ↔
      unfinished «rabbi-ila-jerusalem» (p i) (r i)) ↔ ∀ i, p i ↔ r i := by
  simp only [agree]

theorem indistinguishableDelays (process rest : Nat) :
    (∀ t, unfinished «rav-chisda» (process ≤ t) (rest ≤ t) ↔
      unfinished «rabbi-ila-jerusalem» (process ≤ t) (rest ≤ t)) ↔ process = rest := by
  simp only [agree]
  constructor
  · intro h
    have a := h process
    have b := h rest
    omega
  · rintro rfl _
    rfl

end Talmud.SieveRest
