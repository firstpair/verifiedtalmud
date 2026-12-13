import VerifiedTalmud.Catalog

namespace Talmud.PaschalLabel
open Catalog

/- SOURCE: Zevachim 99b:15–17.
MODELING: Compare Hisda’s incidental mention and Sheshet’s linked peace offering. Operative means the label denotes a separate intended case. -/

def incidental (p : Person) (label : Prop) (operative : Prop) := p=«rav-chisda» ∧ (label → ¬operative)

def linked (p : Person) (label : Prop) (operative : Prop) (peace : Prop) := p=«rav-sheshet» ∧ (label → operative ∧ peace)

theorem distinctResolutions (label : Prop) (operative : Prop) (peace : Prop) : incidental «rav-chisda» label operative ∧ linked «rav-sheshet» label operative peace → ¬label := by
  unfold incidental linked at *
  grind

theorem sharedExclusion (label : Prop) (operative : Prop) (peace : Prop) : label → incidental «rav-chisda» label operative ∨ linked «rav-sheshet» label operative peace → ¬(operative ∧ ¬peace) := by
  unfold incidental linked at *
  grind

end Talmud.PaschalLabel
