import VerifiedTalmud.Catalog

namespace Talmud.AssemblyRedundancy
open Catalog
set_option autoImplicit false

def needsText (c k : Prop) := (c ∧ ¬k)

theorem asymmetry (c : Prop) (x : c) : needsText c False ∧ ¬needsText c True := by
  unfold needsText at *
  grind

theorem sufficient (c k : Prop) (x : needsText c k) : ¬needsText k c ∧ ¬k := by
  unfold needsText at *
  grind

end Talmud.AssemblyRedundancy
