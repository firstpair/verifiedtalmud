import VerifiedTalmud.Catalog

namespace Talmud.BarleyBoneModes
open Catalog
set_option autoImplicit false

def required (b c t s : Prop) := (s ↔ c ∨ t ∧ ¬b)

theorem difference (c t u v : Prop) (x : required True c t u) (y : required False c t v) : (¬(u ↔ v) ↔ t ∧ ¬c) ∧ (u → v) := by
  unfold required at *
  grind

theorem negative (b c t : Prop) (x : required b c t False) (h : t) : b ∧ ¬c := by
  unfold required at *
  grind

end Talmud.BarleyBoneModes
