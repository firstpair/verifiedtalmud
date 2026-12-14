import VerifiedTalmud.Catalog

namespace Talmud.EldersAndProvision
open Catalog
set_option autoImplicit false

def escort (c s f e : Prop) := (¬(c ∧ ¬f) ∧ ¬(s ∧ ¬e))

theorem both (c s f e : Prop) (h : escort c s f e) (k : c ∧ s) : f ∧ e := by
  unfold escort at *
  grind

theorem neither (c s f e : Prop) (h : escort c s f e) (k : ¬f ∧ ¬e) : ¬c ∧ ¬s := by
  unfold escort at *
  grind

end Talmud.EldersAndProvision
