import VerifiedTalmud.Catalog

namespace Talmud.AnonymousPrecedent
open Catalog

/- SOURCE: Shabbat 126b:4–5.
MODELING: Model the challenge to decisive reliance on anonymity when the latch precedent also has that status. Practice denotes the stronger reported example. -/

def tie (firstAnon : Prop) (latchAnon : Prop) := firstAnon ∧ latchAnon

def decide (practice : Prop) (firstPreferred : Prop) := practice → firstPreferred

def symmetry (firstAnon : Prop) (latchAnon : Prop) (firstPreferred : Prop) := firstAnon ∧ latchAnon → ¬firstPreferred

theorem breakingParity (firstAnon : Prop) (latchAnon : Prop) (practice : Prop) (firstPreferred : Prop) : tie firstAnon latchAnon → practice → decide practice firstPreferred → ¬symmetry firstAnon latchAnon firstPreferred := by
  unfold tie decide symmetry at *
  grind

theorem whatAnonymityLeavesOpen (firstAnon : Prop) (latchAnon : Prop) (practice : Prop) (firstPreferred : Prop) : tie firstAnon latchAnon → symmetry firstAnon latchAnon firstPreferred → decide practice firstPreferred → ¬practice ∧ ¬firstPreferred := by
  unfold tie decide symmetry at *
  grind

end Talmud.AnonymousPrecedent
