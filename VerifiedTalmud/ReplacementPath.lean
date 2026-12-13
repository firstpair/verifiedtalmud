import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 80b:4. Rava and Abaye on three recovered alternatives. Zeira draws a parallel concerning grazing in §§5–6.
MODEL: Positions 0,1,2 in designation order. Rava’s extra loaves attach at distance two, Zeira’s grazing case uses opposite endpoints.
-/
namespace Talmud.ReplacementPath
open Catalog

def loaves (v : Person) (chosen other : Fin 3) :=
  v=«rava» ∧ (chosen.val+2=other.val ∨ other.val+2=chosen.val)

def grazes (v : Person) (a b : Fin 3) :=
  v=«rav-zera» ∧ a≠b ∧ a.val≠1 ∧ b.val≠1

theorem parallel (a b : Fin 3) :
    loaves «rava» a b ↔ grazes «rav-zera» a b := by
  simp [loaves,grazes]; omega

theorem unique (a b c : Fin 3) (h : loaves «rava» a b) (k : loaves «rava» a c) :
    b=c := by
  simp [loaves] at *; omega

theorem separator (a : Fin 3) :
    (∃ b, loaves «rava» a b ∧ ¬loaves «abaye» a b) ↔ a.val≠1 := by
  simp [loaves,«rava»,«abaye»]
  constructor
  · rintro ⟨b,h⟩; omega
  · intro h; exact ⟨⟨2-a.val,by omega⟩,by simp; omega⟩

end Talmud.ReplacementPath
