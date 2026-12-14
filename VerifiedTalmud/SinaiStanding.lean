import VerifiedTalmud.Catalog

namespace Talmud.SinaiStanding
open Catalog

/- SOURCE: Jerusalem Talmud Bikkurim 3:3:13.
MODELING: Compare the students’ ordinary four-cubit rule with Yannai’s exceptional standing as soon as Judah is seen. Assume visibility in both applications. -/

def standard (distance : Nat) (visible : Prop) := visible ∧ distance≤4

def exception (p : Person) (visible : Prop) := p=«rabbi-yannai» ∧ visible

theorem standEarlier (distance : Nat) (visible : Prop) : exception «rabbi-yannai» visible ∧ ¬standard distance visible ↔ visible ∧ 4<distance := by
  unfold standard exception at *
  grind

theorem approachMargin (distance : Nat) (visible : Prop) : exception «rabbi-yannai» visible → ∀ n : Nat, standard (distance-n) visible ↔ distance-4≤n := by
  unfold standard exception at *
  grind

end Talmud.SinaiStanding
