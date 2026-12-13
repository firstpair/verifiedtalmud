import VerifiedTalmud.Catalog

namespace Talmud.ClearingDecision
open Catalog

/- SOURCE: Bava Metzia 25b:11–12.
MODELING: Pappa’s distinction is refined to a site initially left alone and later chosen for clearance. Test ordinary containers in that sequence. -/

def clearingDecision (p : Person) (planned : Prop) (later : Prop) := p=«rav-pappa» ∧ (¬planned ∧ later)

theorem criterion (planned : Prop) (later : Prop) (h : clearingDecision «rav-pappa» planned later) : ¬clearingDecision «rav-pappa» later planned := by
  unfold clearingDecision at *
  grind

theorem consequence (planned : Prop) (later : Prop) (extra : Prop) : ¬clearingDecision «rav-pappa» planned later ∧ clearingDecision «rav-pappa» planned (later ∨ extra) ↔ ¬planned ∧ ¬later ∧ extra := by
  unfold clearingDecision at *
  grind

end Talmud.ClearingDecision
