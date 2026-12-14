import VerifiedTalmud.Catalog

namespace Talmud.ThornAnalogy
open Catalog
set_option autoImplicit false

def ranking (s c : Prop) := (c → s)

theorem inference (s c : Prop) (x : ranking s c) (h : ¬s) : ¬c ∧ ¬(¬s → c) := by
  unfold ranking at *
  grind

theorem counterexample (c : Prop) : ¬ranking False c ↔ c := by
  unfold ranking at *
  grind

end Talmud.ThornAnalogy
