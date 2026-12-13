import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 7:1:2. Yirmeyah reports Ḥiyya bar Abba's explanation. A general three-handbreadth work radius would cover the side as well.
MODEL: Ordinary soil, comparing two proposed geometries, not assigning the rejected explanation to Akiva.
-/
namespace Talmud.LateralSeed
open Catalog

def clear (v : Person) (above : Prop) (n : Nat) :=
  ((v=«rabbi-chiyya-b-abba» ∨ v=«rabbi-yirmeyah») ∧ (above → 3≤n))

theorem separation (a : Prop) (n : Nat) :
    (clear «rabbi-chiyya-b-abba» a n ∧ ¬ 3≤n) ↔ ¬a ∧ n<3 := by
  simp [clear]; grind

theorem range (a : Prop) :
    (∀ n, clear «rabbi-yirmeyah» a n ↔ 3≤n) ↔ a := by
  simp [clear]
  constructor
  · intro h; specialize h 0; simp at h; exact h
  · intro h; simp [h]

end Talmud.LateralSeed
