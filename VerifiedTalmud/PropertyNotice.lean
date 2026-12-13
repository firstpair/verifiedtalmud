import VerifiedTalmud.Catalog

namespace Talmud.PropertyNotice
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 8:3:1–2.
MODELING: Simeon prohibits sale initially in either case. For retrospective validity compare Yohanan’s realty and movable distinction with Yose ben Hanina’s acquisition in the husband’s presence or while he was overseas. Assume each pair exhaustive for this comparison. -/

def stands (p : Person) (land present : Prop) :=
  (p = «rabbi-yochanan-b-napacha» ∧ ¬land) ∨
  (p = «rabbi-yose-b-chanina» ∧ ¬present)

theorem agreement (l p : Prop) :
    (stands «rabbi-yochanan-b-napacha» l p ↔ stands «rabbi-yose-b-chanina» l p) ↔
    (l ↔ p) := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-yose-b-chanina» := by decide
  unfold stands
  grind

theorem overseasLand (l p : Prop) :
    (stands «rabbi-yose-b-chanina» l p ∧ ¬stands «rabbi-yochanan-b-napacha» l p) ↔
    l ∧ ¬p := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-yose-b-chanina» := by decide
  unfold stands
  grind

theorem distinguish (x y : Prop) :
    ∃ l p, (stands «rabbi-yochanan-b-napacha» l p ↔ x) ∧
           (stands «rabbi-yose-b-chanina» l p ↔ y) := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-yose-b-chanina» := by decide
  exact ⟨¬x,¬y,by unfold stands; grind⟩

end Talmud.PropertyNotice
