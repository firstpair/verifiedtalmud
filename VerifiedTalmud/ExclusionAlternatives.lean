import VerifiedTalmud.Catalog

namespace Talmud.ExclusionAlternatives
open Catalog

/- SOURCE: Yevamot 30b:3–6.
MODELING: Test the proposed exclusion options. Ash denotes adopting Ashi, split the two-teacher reading. Earlier and later are the two respective targets available for exclusion. -/

def targets (ash : Prop) (split : Prop) (earlier : Prop) (later : Prop) := (earlier → split) ∧ (later → ash)

def needed (earlier : Prop) (later : Prop) := earlier ∨ later

def single (p : Person) (split : Prop) := p=rava ∧ ¬split

theorem noSplit (ash : Prop) (split : Prop) (earlier : Prop) (later : Prop) : targets ash split earlier later → needed earlier later → single rava split → later ∧ ash := by
  unfold targets needed single at *
  grind

theorem otherDirection (ash : Prop) (split : Prop) (earlier : Prop) (later : Prop) : targets ash split earlier later → needed earlier later → ¬ash → split ∧ ¬single rava split := by
  unfold targets needed single at *
  grind

end Talmud.ExclusionAlternatives
