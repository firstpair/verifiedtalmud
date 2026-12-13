import VerifiedTalmud.Catalog

namespace Talmud.ImpuritySequence
open Catalog

/- SOURCE: Zevachim 108a:12–14.
MODELING: Rava distinguishes bodily impurity first from food impurity first. Use distinct times, with extension representing the disputed application of migo in the latter case. -/

def impuritySequence (p : Person) (body : Nat) (meat : Nat) (extend : Prop) := p=rava ∧ (body<meat ∨ (meat<body ∧ extend))

theorem criterion (body : Nat) (meat : Nat) : impuritySequence rava body meat True ∧ ¬impuritySequence rava body meat False ↔ meat<body := by
  unfold impuritySequence at *
  grind

theorem consequence (body : Nat) (meat : Nat) : impuritySequence rava body meat True ∧ impuritySequence rava body meat False ↔ body<meat := by
  unfold impuritySequence at *
  grind

end Talmud.ImpuritySequence
