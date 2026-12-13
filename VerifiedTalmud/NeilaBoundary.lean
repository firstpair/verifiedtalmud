import VerifiedTalmud.Catalog

namespace Talmud.NeilaBoundary
open Catalog
set_option autoImplicit false

def late (p : Person) (n a : Prop) := p=«rabbi-yose-b-chalafta» ∧ (a ↔ ¬n)

theorem contrast (n m : Prop) (x : late «rabbi-yose-b-chalafta» n True) (y : late «rabbi-yose-b-chalafta» m False) : ¬n ∧ m ∧ ¬(n ↔ m) := by
  unfold late at *
  grind

theorem switch (n a : Prop) (x : late «rabbi-yose-b-chalafta» n a) : late «rabbi-yose-b-chalafta» (¬n) (¬a) ∧ ¬late «rabbi-yose-b-chalafta» (¬n) a := by
  unfold late at *
  grind

end Talmud.NeilaBoundary
