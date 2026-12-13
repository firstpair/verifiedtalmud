import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 1:2:2. Yose ben Perora's objection to Eliezer at Oblin.
MODEL: Measure the free gap after one lath in half-handbreadths. Assume a second lath extends across the gap. Contrast three handbreadths with a thinner feasible lath.
-/
namespace Talmud.OblinOpening
open Catalog

def closes (speaker : Person) (gap width : Nat) :=
  speaker = «rebbi-yose-b-perora» ∧ gap ≤ width

theorem diagnostic (g : Nat) :
    (closes «rebbi-yose-b-perora» g 6 ∧
      (∃ w, 0 < w ∧ ¬ closes «rebbi-yose-b-perora» g w)) ↔
       2 ≤ g ∧ g ≤ 6 := by
  simp [closes]
  constructor
  · rintro ⟨h,w,p,q⟩; omega
  · intro h; exact ⟨by omega, 1, by omega, by omega⟩

theorem refinement (g : Nat) (h : 0 < g) :
    closes «rebbi-yose-b-perora» (g*2) 12 ↔
      closes «rebbi-yose-b-perora» (g*2) 12 ∧
      ¬ closes «rebbi-yose-b-perora» (g*2) 1 := by
  simp [closes]; omega

end Talmud.OblinOpening
