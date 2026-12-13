import VerifiedTalmud.Catalog

namespace Talmud.SpeechBeforeDead
open Catalog

/- SOURCE: Berakhot 3b:17–19.
MODELING: Compare Abba bar Kahana’s alternative transmissions, keeping the bracketed even reading for the broader one. -/

def narrow (p : Person) (relevant : Prop) (torahTopic : Prop) := p=«rebbi-abba-b-kahana» ∧ ¬relevant ∧ torahTopic

def broad (p : Person) (relevant : Prop) := p=«rebbi-abba-b-kahana» ∧ ¬relevant

theorem additionalRestraint (relevant : Prop) (torahTopic : Prop) : broad «rebbi-abba-b-kahana» relevant ∧ ¬narrow «rebbi-abba-b-kahana» relevant torahTopic ↔ ¬relevant ∧ ¬torahTopic := by
  unfold narrow broad at *
  grind

theorem sharedGround (relevant : Prop) (torahTopic : Prop) : torahTopic → (narrow «rebbi-abba-b-kahana» relevant torahTopic ↔ broad «rebbi-abba-b-kahana» relevant) := by
  unfold narrow broad at *
  grind

end Talmud.SpeechBeforeDead
