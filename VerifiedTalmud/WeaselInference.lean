import VerifiedTalmud.Catalog

namespace Talmud.WeaselInference
open Catalog
set_option autoImplicit false

/- Consider the finite chain of transfers alone, before the separate
   question of how to stop renewed suspicions. -/
def chain (p : Person) (town court place room : Prop) :=
  p = «rabbi-yonah» ∧ (town → court) ∧ (court → place) ∧ (place → room)

theorem reversal (t c p r : Prop) :
    chain «rabbi-yonah» t c p r ↔ ((¬r → ¬p) ∧ (¬p → ¬c) ∧ (¬c → ¬t)) := by
  unfold chain
  grind

theorem stop (t c p r : Prop) (h : chain «rabbi-yonah» t c p r) (hr : ¬r) :
    ¬p ∧ ¬c ∧ ¬t := by unfold chain at h; grind

theorem no_reverse :
    ∃ t c p r, chain «rabbi-yonah» t c p r ∧ ¬t ∧ r :=
  ⟨False,False,False,True,by simp [chain]⟩

end Talmud.WeaselInference
