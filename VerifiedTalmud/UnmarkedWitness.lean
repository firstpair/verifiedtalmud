import VerifiedTalmud.Catalog

namespace Talmud.UnmarkedWitness
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 4:1:20.
MODELING: Use Ishmael’s default count and its explicit exception. Extra means another qualified witness available for joining. Meeting the count alone does not resolve oath liability. -/

def ready (p : Person) (present : Nat) (singular : Prop) := p=«rabbi-yishmael-b-elisha» ∧ (present≥2 ∨ (singular ∧ present≥1))

def canJoin (present : Nat) (extra : Prop) (singular : Prop) := extra ∧ (present+1≥2 ∨ singular)

theorem potentialPair (present : Nat) (extra : Prop) (singular : Prop) : ¬singular → (¬ready «rabbi-yishmael-b-elisha» present singular ∧ canJoin present extra singular ↔ present=1 ∧ extra) := by
  unfold ready canJoin at *
  grind

theorem explicitException (present : Nat) (extra : Prop) (singular : Prop) : singular → (¬ready «rabbi-yishmael-b-elisha» present singular ∧ canJoin present extra singular ↔ present=0 ∧ extra) := by
  unfold ready canJoin at *
  grind

end Talmud.UnmarkedWitness
