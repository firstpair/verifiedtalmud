import VerifiedTalmud.Catalog

namespace Talmud.WheatDwell
open Catalog

/- SOURCE: Eruvin 4a:11–12.
MODELING: Use the wheat example from the exposition of Hanan’s verse. The subsequent quotation supplies the rule. A positive wheat duration is a parameter, and any comparison to longer barley time is conditional. No conclusion on written versus oral authority. -/

def affected (p : Person) (worn : Prop) (wheat elapsed : Nat) :=
  p = «rav-hanan» ∧ (worn → wheat ≤ elapsed)

theorem distinction (w t : Nat) :
    (affected «rav-hanan» False w t ∧ ¬affected «rav-hanan» True w t)
      ↔ t < w := by
  simp [affected]

theorem substitute (w barley t : Nat) :
    (affected «rav-hanan» True w t ∧ ¬affected «rav-hanan» True barley t)
      ↔ w ≤ t ∧ t < barley := by
  simp [affected]

theorem recover (w v : Nat) :
    (∀ t, affected «rav-hanan» True w t ↔ affected «rav-hanan» True v t)
      ↔ w = v := by
  simp [affected]
  constructor
  · intro h
    have := h w
    have := h v
    omega
  · grind

end Talmud.WheatDwell
