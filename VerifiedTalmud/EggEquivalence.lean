import VerifiedTalmud.Catalog

namespace Talmud.EggEquivalence
open Catalog
set_option autoImplicit false

/- Rav Nahman's alignment of the two restrictions in this explanation. -/
def alignment (via : Person) (setAside newItem : Prop) :=
  via = «rav-nachman-b-yaakov» ∧ (setAside ↔ newItem)

theorem disputed_case (m n : Prop) (h : m → n) :
    ¬alignment «rav-nachman-b-yaakov» m n ↔ ¬m ∧ n := by
  unfold alignment
  grind

theorem paired (m n x y : Prop)
    (a : alignment «rav-nachman-b-yaakov» m n)
    (b : alignment «rav-nachman-b-yaakov» x y) :
    (m ↔ x) ↔ (n ↔ y) := by
  unfold alignment at a b
  grind

theorem recover (m n x y : Prop)
    (a : alignment «rav-nachman-b-yaakov» m n)
    (b : alignment «rav-nachman-b-yaakov» x y)
    (egg : ¬n ∧ y) : ¬m ∧ x :=
  ⟨fun hm => egg.1 (a.2.mp hm), b.2.mpr egg.2⟩

end Talmud.EggEquivalence
