import VerifiedTalmud.Catalog

namespace Talmud.BarrelLayers
open Catalog
set_option autoImplicit false

def acceptable (p : Person) (firstChoice afterFact : Prop) :=
  p=«rabbi-chiyya» ∧ ¬firstChoice ∧ afterFact

theorem two (a b c d : Prop) (x : acceptable «rabbi-chiyya» a b) (y : acceptable «rabbi-chiyya» c d) :
    (a ↔ c) ∧ (b ↔ d) ∧ ¬(a ↔ d) := by
  unfold acceptable at *
  grind

theorem failure (a b c : Prop) (x : acceptable «rabbi-chiyya» a b) (y : ¬acceptable «rabbi-chiyya» a c) : ¬c ∧ ¬(b ↔ c) := by
  unfold acceptable at *
  grind

end Talmud.BarrelLayers
