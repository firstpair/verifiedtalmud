import VerifiedTalmud.Catalog

namespace Talmud.AmphoraLid
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 22:3:1.
MODELING: Compare the disputed stopper case with the adjacent restrictions. Use the permission to open for food without making a vessel, exclude the side opening, and apply Yose’s statement only to the ordinary stopper case. -/

def permitted (p : Person) (food makeVessel stopper : Prop) :=
  (food ∧ ¬makeVessel) ∨ (p=«rabbi-yose-b-chalafta» ∧ stopper)

theorem split (f m s : Prop) :
    (permitted «rabbi-yose-b-chalafta» f m s ∧ ¬permitted «rabbi-yehudah-b-ilai» f m s) ↔
    s ∧ (¬f ∨ m) := by
  have n : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold permitted
  grind

theorem common (f m s : Prop) :
    (permitted «rabbi-yose-b-chalafta» f m s ∧ permitted «rabbi-yehudah-b-ilai» f m s) ↔
    f ∧ ¬m := by
  have n : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold permitted
  grind

end Talmud.AmphoraLid
