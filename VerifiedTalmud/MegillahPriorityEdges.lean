import VerifiedTalmud.Catalog

namespace Talmud.MegillahPriorityEdges
open Catalog
set_option autoImplicit false

def priority (p : Person) (b s t m : Nat) := p=«rava» ∧ (b<m ∧ m<s ∧ m<t)

theorem burial (b s t m : Nat) (x : priority «rava» b s t m) : b+2≤min s t ∧ m<min s t := by
  unfold priority at *
  grind

theorem openLower (b s t m : Nat) (x : priority «rava» b s t m) : priority «rava» b t s m ∧ priority «rava» b s s m := by
  unfold priority at *
  grind

end Talmud.MegillahPriorityEdges
