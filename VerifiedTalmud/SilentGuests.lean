import VerifiedTalmud.Catalog

namespace Talmud.SilentGuests
open Catalog

/- SOURCE: Sukkah 10b:4–5.
MODELING: Use Hisda's reported objection to the decoration and the guests' exemption as rival explanations for silence. Assume only these two possible defenses for this test. No general inference from silence is made. -/

def defense (p : Person) (exempt : Prop) (silent : Prop) (retracted : Prop) := p=«rav-chisda» ∧ (silent → exempt ∨ retracted)

def inference (p : Person) (silent : Prop) (retracted : Prop) := p=«rav-nachman-b-yaakov» ∧ (silent → retracted)

theorem counterexampleToRetraction (exempt : Prop) (silent : Prop) (retracted : Prop) : defense «rav-chisda» exempt silent retracted ∧ ¬inference «rav-nachman-b-yaakov» silent retracted ↔ silent ∧ exempt ∧ ¬retracted := by
  unfold defense inference at *
  grind

theorem whichEvidenceWouldDecide (exempt : Prop) (silent : Prop) (retracted : Prop) : defense «rav-chisda» exempt silent retracted → silent → ¬exempt → retracted ∧ inference «rav-nachman-b-yaakov» silent retracted := by
  unfold defense inference at *
  grind

end Talmud.SilentGuests
