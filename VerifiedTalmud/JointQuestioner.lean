import VerifiedTalmud.Catalog

namespace Talmud.JointQuestioner
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 7:3:5.
MODELING: Hold the two-person doubt fixed. Proxy denotes one asking for both, distinct from both appearing. -/

def judah (p : Person) (together : Prop) := p=«rabbi-yehudah-b-ilai» ∧ together

def yose (p : Person) (together : Prop) (proxy : Prop) := p=«rabbi-yose-b-chalafta» ∧ (together ∨ proxy)

theorem extraJointCases (together : Prop) (proxy : Prop) : yose «rabbi-yose-b-chalafta» together proxy ∧ ¬judah «rabbi-yehudah-b-ilai» together ↔ proxy ∧ ¬together := by
  unfold judah yose at *
  grind

theorem guaranteedPurity (together : Prop) (proxy : Prop) : ¬judah «rabbi-yehudah-b-ilai» together ∧ ¬yose «rabbi-yose-b-chalafta» together proxy ↔ ¬together ∧ ¬proxy := by
  unfold judah yose at *
  grind

end Talmud.JointQuestioner
