import VerifiedTalmud.Catalog

namespace Talmud.ShavingDelay
open Catalog
set_option autoImplicit false

def consequence (p : Person) (u w : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ u → w

theorem challenge (u w : Prop) (h : consequence «rabbi-eliezer-b-hyrcanus» u w) (a : u) : w ∧ ¬consequence «rabbi-eliezer-b-hyrcanus» u (¬w) := by
  unfold consequence at *
  grind

theorem reverse (u w : Prop) (h : consequence «rabbi-eliezer-b-hyrcanus» u w) (a : ¬w) : ¬u ∧ ¬consequence «rabbi-eliezer-b-hyrcanus» True w := by
  unfold consequence at *
  grind

end Talmud.ShavingDelay
