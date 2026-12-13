import VerifiedTalmud.Catalog

namespace Talmud.VillageMealClock
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 1:1:2–3.
MODELING: Model Rabbi Hiyya's Friday meal and priestly entry by ticks. Test an advance of a late meal for a village schedule without assigning a fixed hour. Near means within a chosen symmetric tolerance. -/

def near (p : Person) (priest : Nat) (meal : Nat) (tolerance : Nat) := p=«rabbi-chiyya» ∧ meal≤priest+tolerance ∧ priest≤meal+tolerance

theorem advanceRequired (priest : Nat) (meal : Nat) (early : Nat) (tolerance : Nat) : ¬near «rabbi-chiyya» priest meal tolerance → priest≤meal → near «rabbi-chiyya» priest (meal-early) tolerance → meal-(priest+tolerance)≤early := by
  unfold near at *
  grind

theorem smallestCorrection (priest : Nat) (meal : Nat) (tolerance : Nat) : priest≤meal → near «rabbi-chiyya» priest (meal-(meal-(priest+tolerance))) tolerance := by
  unfold near at *
  grind

end Talmud.VillageMealClock
