import VerifiedTalmud.Catalog

namespace Talmud.ReadingAndTeaching
open Catalog

/- SOURCE: Sotah 22a:4.
MODELING: Meir’s full daily Shema with blessings and the separate teaching criterion of Jonathan son of Yosef. -/

def reading (p : Person) (morning : Prop) (evening : Prop) := p=«rabbi-meir» ∧ ¬(morning ∧ evening)

def teaching (sons : Prop) (teach : Prop) := sons ∧ ¬teach

theorem dailyGap (morning : Prop) (evening : Prop) : morning → (reading «rabbi-meir» morning evening ↔ ¬evening) := by
  unfold reading at *
  grind

theorem distinctScope (morning : Prop) (evening : Prop) (sons : Prop) (teach : Prop) : ¬sons → ¬teaching sons teach ∧ (reading «rabbi-meir» morning evening ↔ (¬morning ∨ ¬evening)) := by
  unfold reading teaching at *
  grind

end Talmud.ReadingAndTeaching
