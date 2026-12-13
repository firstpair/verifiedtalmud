import VerifiedTalmud.Catalog

namespace Talmud.CloudAndCrescent
open Catalog

/- SOURCE: Rosh Hashanah 24a:8.
MODELING: Use Abaye's case of an accidental first sighting followed by unsuccessful deliberate observation. Test only the specific disqualification; no converse acceptance rule. -/

def barred (p : Person) (initial : Prop) (rechecked : Prop) (confirmed : Prop) (testify : Prop) := p=abaye ∧ (initial ∧ rechecked ∧ ¬confirmed → ¬testify)

def shortcut (initial : Prop) (testify : Prop) := initial → testify

theorem failedVerification (initial : Prop) (rechecked : Prop) (confirmed : Prop) (testify : Prop) : barred abaye initial rechecked confirmed testify → initial → rechecked → ¬confirmed → ¬shortcut initial testify := by
  unfold barred shortcut at *
  grind

theorem noInferenceFromNoRecheck (initial : Prop) (rechecked : Prop) (confirmed : Prop) : initial → ¬confirmed → (barred abaye initial rechecked confirmed True ∧ barred abaye initial rechecked confirmed False ↔ ¬rechecked) := by
  unfold barred at *
  grind

end Talmud.CloudAndCrescent
