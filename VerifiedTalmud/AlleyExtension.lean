import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 10a:7. Rami bar Abba in Rav Huna's name on a side post flush inside and visible outside. See 10a:8 for the deductions.
MODEL: Whole cubits of positive projection and distance along the alley. Open interval up to the inner edge.
-/
namespace Talmud.AlleyExtension
open Catalog

def usable (v : Person) (length projection x : Nat) :=
  v = «rami-b-abba» ∧ 0 < projection ∧ projection < 4 ∧ x < length

theorem frontier (l p x : Nat) (h : usable «rami-b-abba» l p x) :
    ¬ usable «rami-b-abba» l (p+1) x ↔ p = 3 := by
  simp [usable] at *
  omega

theorem interior (l p x : Nat) (h : usable «rami-b-abba» l p x) :
    x < l ∧ ∀ y, l ≤ y → y < l + p → ¬ usable «rami-b-abba» l p y := by
  simp [usable] at *
  grind

end Talmud.AlleyExtension
