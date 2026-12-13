import VerifiedTalmud.Catalog

namespace Talmud.ShepherdDough
open Catalog
set_option autoImplicit false

def analogy (speaker : Person) (divisible shared : Prop) :=
  speaker = «rabbi-chana-b-chanilai» ∧ divisible ∧ shared

def objection (speaker : Person) (divisible shared available : Prop) :=
  speaker = «rav-chisda» ∧ divisible ∧ shared ∧ ¬available

theorem present_alternative (d s a : Prop)
    (h : analogy «rabbi-chana-b-chanilai» d s) :
    ¬objection «rav-chisda» d s a ↔ a := by
  unfold analogy at h
  unfold objection
  grind

theorem future_only (d s : Prop) (h : analogy «rabbi-chana-b-chanilai» d s) :
    objection «rav-chisda» d s False ∧ ¬objection «rav-chisda» d s True := by
  unfold analogy at h
  unfold objection
  grind

end Talmud.ShepherdDough
