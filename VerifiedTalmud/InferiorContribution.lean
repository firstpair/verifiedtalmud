import VerifiedTalmud.Catalog

namespace Talmud.InferiorContribution
open Catalog

/- SOURCE: Bava Metzia 56a:5.
MODELING: Ilai's argument uses liability as evidence of effective sanctification. Choice means the best was selected. Keep the impersonal implication separate from a converse of the verse. -/

def textRule (sin : Prop) (choice : Prop) := choice → ¬sin

def argument (valid : Prop) (sin : Prop) := ¬valid → ¬sin

theorem twoConclusions (valid : Prop) (sin : Prop) (choice : Prop) : textRule sin choice → argument valid sin → sin → valid ∧ ¬choice := by
  unfold textRule argument at *
  grind

theorem noAutomaticLiability (valid : Prop) (choice : Prop) : valid → ¬choice → ∀ b : Prop, textRule b choice ∧ argument valid b := by
  unfold textRule argument at *
  grind

end Talmud.InferiorContribution
