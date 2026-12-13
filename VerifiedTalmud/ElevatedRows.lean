import VerifiedTalmud.Catalog

namespace Talmud.ElevatedRows
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 4:5:1.
MODELING: Only the fence case is modeled. The wording contrasts below ten with above ten. Parameterize equality rather than silently choosing a reading. A common trellis is treated as Judah’s overriding condition. -/

def joins (p : Person) (height : Nat) (tie overhead : Prop) :=
  height < 10 ∨ (height = 10 ∧ tie) ∨ (p = «rabbi-yehudah-b-ilai» ∧ overhead)

theorem sensitive (h : Nat) (t : Prop) :
    (joins «rabbi-yehudah-b-ilai» h True t ∧ ¬joins «rabbi-yehudah-b-ilai» h False t)
    ↔ h = 10 ∧ ¬t := by
  unfold joins
  grind

theorem independent (h : Nat) :
    (∀ tie, joins «rabbi-yehudah-b-ilai» h tie True ∧
      ¬joins «rabbi-yehudah-b-ilai» h tie False) ↔ 10 < h := by
  constructor
  · intro f
    have := f True
    unfold joins at this
    grind
  · unfold joins
    grind

theorem monotone (h k : Nat) (tie trellis : Prop) (low : h ≤ k)
    (a : joins «rabbi-yehudah-b-ilai» k tie trellis) :
    joins «rabbi-yehudah-b-ilai» h tie trellis := by
  unfold joins at *
  grind

end Talmud.ElevatedRows
