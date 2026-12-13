import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 57b:1. Yissakhar's argument from the daily offering and Rabbi Shimon's comparison quoted by Rav Ashi at 57b:2.
MODEL: If the goat were better the daily offering would use it. Test what follows about relative rank without assuming unequal quality.
-/
namespace Talmud.LambPriority
open Catalog

def argument (v : Person) (lamb goat : Nat) (dailyGoat : Prop) :=
  v = «issachar-the-man-of-kfar-barkai» ∧ (goat > lamb → dailyGoat)

theorem weakBound (l g : Nat) :
    argument «issachar-the-man-of-kfar-barkai» l g False ↔ g ≤ l := by
  simp [argument]

theorem strictNeedsMore (l g : Nat)
    (h : argument «issachar-the-man-of-kfar-barkai» l g False) :
    l > g ↔ l ≠ g := by
  rw [weakBound] at h
  omega

theorem equalityCase (q : Nat) :
    argument «issachar-the-man-of-kfar-barkai» q q False ∧ ¬ q > q := by
  simp [weakBound]

end Talmud.LambPriority
