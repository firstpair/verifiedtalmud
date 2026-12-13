import VerifiedTalmud.Catalog

namespace Talmud.DreamAnatomy
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 4:6:9.
MODELING: Rabbi Ishmael son of Rabbi Yose distinguishes the dreamer's bodily pair from the oven opening and the vessel handles. Count the two dreams separately. -/

def reading (p : Person) (eyes : Nat) (ears : Nat) (oven : Nat) (jar : Nat) := p=«rabbi-yishmael-b-yose» ∧ eyes=2+oven ∧ ears=2+jar

theorem uniqueAdditions (eyes : Nat) (ears : Nat) (oven : Nat) (jar : Nat) : reading «rabbi-yishmael-b-yose» eyes ears oven jar → eyes=3 → ears=4 → oven=1 ∧ jar=2 := by
  unfold reading at *
  grind

theorem comparativeRecovery (eyes : Nat) (ears : Nat) (oven : Nat) (jar : Nat) : reading «rabbi-yishmael-b-yose» eyes ears oven jar → (ears=eyes+1 ↔ jar=oven+1) := by
  unfold reading at *
  grind

end Talmud.DreamAnatomy
