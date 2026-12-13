import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 70b:8. Joshua answers the case of the Shunammite’s son by distinguishing the dead from the living.
MODEL: Current corpse status alone is at issue. Record a death followed by revival and assume no subsequent death within the interval.
-/
namespace Talmud.RevivedStatus
open Catalog

def transmits (v : Person) (death revival now : Nat) :=
  v=«rabbi-yehoshua-b-hananyah» ∧ death≤now ∧ now<revival

theorem pastDeath (d r t : Nat) (h : d<r) :
    (d≤t ∧ ¬ transmits «rabbi-yehoshua-b-hananyah» d r t) ↔ r≤t := by
  simp [transmits]; omega

theorem cannotUsePast (d r : Nat) (h : d<r) (f : Prop → Prop) :
    ¬∀ t, transmits «rabbi-yehoshua-b-hananyah» d r t ↔ f (d≤t) := by
  intro hf
  have hd := hf d
  have hr := hf r
  simp [transmits,h,Nat.le_of_lt h] at hd hr
  exact hr hd

end Talmud.RevivedStatus
