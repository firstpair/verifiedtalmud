import VerifiedTalmud.Catalog

namespace Talmud.PrayerIndicators
open Catalog
set_option autoImplicit false

def assurance (speaker : Person) (focus fruit heard : Prop) :=
  (speaker = «rabbi-shmuel-b-nahmani» ∧ (focus → heard)) ∨
  (speaker = «rabbi-yehoshua-b-levi» ∧ (fruit → heard))

theorem joint (a b c : Prop) :
    assurance «rabbi-shmuel-b-nahmani» a b c ∧ assurance «rabbi-yehoshua-b-levi» a b c ↔
      (a ∨ b → c) := by
  simp [assurance,show «rabbi-shmuel-b-nahmani» ≠ «rabbi-yehoshua-b-levi» by decide,
    show «rabbi-yehoshua-b-levi» ≠ «rabbi-shmuel-b-nahmani» by decide]
  grind

theorem neither (h : Prop) :
    assurance «rabbi-shmuel-b-nahmani» False False h ∧
    assurance «rabbi-yehoshua-b-levi» False False h := by
  exact (joint _ _ _).mpr (by simp)

end Talmud.PrayerIndicators
