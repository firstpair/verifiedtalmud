import VerifiedTalmud.Catalog

namespace Talmud.RemoteWitnesses
open Catalog

/- SOURCE: Kiddushin 12b:2–4.
MODELING: Test Hisda's extension from a captive to ordinary betrothal against the objection raised by Abaye and Rava. Restrict attention to witness absence. -/

def wide (p : Person) (absent : Prop) (lenient : Prop) := p=«rav-chisda» ∧ (absent → lenient)

def narrow (absent : Prop) (captive : Prop) (lenient : Prop) := absent ∧ captive → lenient

theorem whichCaseDecides (absent : Prop) (captive : Prop) (lenient : Prop) : narrow absent captive lenient ∧ ¬wide «rav-chisda» absent lenient ↔ absent ∧ ¬captive ∧ ¬lenient := by
  unfold wide narrow at *
  grind

theorem whyTheCitedCaseDoesNotSuffice (absent : Prop) (captive : Prop) (lenient : Prop) : captive → (wide «rav-chisda» absent lenient ↔ narrow absent captive lenient) ∧ narrow absent False True ∧ narrow absent False False := by
  unfold wide narrow at *
  grind

end Talmud.RemoteWitnesses
