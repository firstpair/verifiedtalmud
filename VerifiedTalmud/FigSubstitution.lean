import VerifiedTalmud.Catalog

namespace Talmud.FigSubstitution
open Catalog
set_option autoImplicit false

/- Restrict the domain to the three utterances in the explicit comparison. -/
inductive Words | figFormula | breadFormula | breadOnly
  deriving DecidableEq

def binds (p : Person) (w : Words) :=
  p = «rabbi-yochanan-b-napacha» ∧ w ≠ .breadOnly

theorem difference (w : Words) :
    (binds «rabbi-yochanan-b-napacha» w ∧ ¬binds «rabbi-shimon-b-lakish» w) ↔
      w = .figFormula ∨ w = .breadFormula := by
  cases w <;> simp [binds,show «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» by decide]

theorem object_insufficient (f : Bool → Prop) :
    ¬∀ w, binds «rabbi-yochanan-b-napacha» w ↔ f (w == .figFormula) := by
  intro h
  have a := h .breadFormula
  have b := h .breadOnly
  simp [binds] at a b
  exact b a

end Talmud.FigSubstitution
