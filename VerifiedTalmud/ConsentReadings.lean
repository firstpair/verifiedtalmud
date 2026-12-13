import VerifiedTalmud.Catalog

namespace Talmud.ConsentReadings
open Catalog
set_option autoImplicit false

def differs (p : Person) (silent : Prop) (objection limit : Nat) :=
  p=«rabbi-yannai» ∧ silent ∧ 0 < objection ∧ objection ≤ limit

theorem extension (s : Prop) (d m n : Nat) :
    (differs «rabbi-yannai» s d n ∧ ¬differs «rabbi-yannai» s d m) ↔
      s ∧ m<d ∧ d≤n := by
  unfold differs at *
  grind

theorem thirty (s : Prop) (d n : Nat) (x : differs «rabbi-yannai» s d n) :
    ¬differs «rabbi-yannai» s d 30 ↔ 30<d := by
  unfold differs at *
  grind

end Talmud.ConsentReadings
