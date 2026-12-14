import VerifiedTalmud.Catalog

namespace Talmud.ThresholdTransferCoin
open Catalog
set_option autoImplicit false

def incident (p : Person) (l a s : Prop) := p=«rav-pappa» ∧ (l ∧ (l → a) ∧ ¬s)

theorem counter (l a s : Prop) (h : incident «rav-pappa» l a s) : a ∧ ¬(a → s) := by
  unfold incident at *
  grind

theorem limits (l a s : Prop) (x : incident «rav-pappa» l a s) (b : Prop) (k : b → (a → s)) : ¬b ∧ a := by
  unfold incident at *
  grind

end Talmud.ThresholdTransferCoin
