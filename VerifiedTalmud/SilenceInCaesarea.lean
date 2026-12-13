import VerifiedTalmud.Catalog

namespace Talmud.SilenceInCaesarea
open Catalog

/- SOURCE: Chullin 39b:2–4.
MODELING: Separate later evidence of intent from the public pronouncements withheld in Rav Hisda's explanation. Treat inference from later intent to earlier intent as the proposed challenge. -/

def silence (p : Person) (barred : Prop) (allowed : Prop) := p=«rav-chisda» ∧ ¬barred ∧ ¬allowed

def retro (later : Prop) (initial : Prop) := later → initial

theorem noVerdictFromInference (later : Prop) (initial : Prop) (barred : Prop) (allowed : Prop) : silence «rav-chisda» barred allowed → retro later initial → later → initial ∧ ¬barred ∧ ¬allowed := by
  unfold silence retro at *
  grind

theorem competingEvidentialTests (later : Prop) (barred : Prop) (allowed : Prop) : silence «rav-chisda» barred allowed → later → retro later True ∧ ¬retro later False ∧ ¬(¬barred → allowed) := by
  unfold silence retro at *
  grind

end Talmud.SilenceInCaesarea
