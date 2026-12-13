import VerifiedTalmud.Catalog

namespace Talmud.EggVersion
open Catalog
set_option autoImplicit false

def allow (p : Person) (c a : Prop) := p=«rav-geviha-of-bei-katil» ∧ (c ↔ a)

theorem switch (a : Prop) : allow «rav-geviha-of-bei-katil» True a ↔ ¬allow «rav-geviha-of-bei-katil» False a := by
  unfold allow at *
  grind

theorem infer (c a : Prop) (x : allow «rav-geviha-of-bei-katil» c a) : allow «rav-geviha-of-bei-katil» (¬c) (¬a) ∧ ¬allow «rav-geviha-of-bei-katil» c (¬a) := by
  unfold allow at *
  grind

end Talmud.EggVersion
