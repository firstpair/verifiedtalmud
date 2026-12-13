import VerifiedTalmud.Catalog
/-! 33b:11. CONTRADICTION The reported number of sin offerings rules out a deliberate exchange in this argument. -/
namespace Talmud.UnintentionalExchange
open Catalog

def premise (p : Person) (deliberate : Prop) (n : Nat) := p = «rabbi-chiyya» ∧ n = 16 ∧ (deliberate → n = 0)

theorem unintentional (d : Prop) (n : Nat) (h : premise «rabbi-chiyya» d n) : ¬d := by
  intro k
  have a := h.2.2 k
  have b := h.2.1
  omega

theorem uniform (d : Prop) (each : Nat) (h : premise «rabbi-chiyya» d (4*each)) :
    each = 4 ∧ ¬d := by
  have b := h.2.1
  exact ⟨by omega,unintentional _ _ h⟩

end Talmud.UnintentionalExchange
