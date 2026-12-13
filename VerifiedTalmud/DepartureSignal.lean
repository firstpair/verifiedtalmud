import VerifiedTalmud.Catalog
/-! 19a:4–5. Rav Ashi’s proposed distinction and the challenge that withdrawal depends on both realizations. -/
namespace Talmud.DepartureSignal
open Catalog

inductive Cue where | impurity | temple deriving DecidableEq
def proposed (p : Person) (c : Cue) := p = «rav-ashi» ∧ c = .impurity
def leaves (c : Cue) (otherKnown : Bool) : Bool :=
  match c with | .impurity => true && otherKnown | .temple => otherKnown && true
theorem indistinct (b : Bool) : leaves .impurity b = leaves .temple b ∧
    proposed «rav-ashi» .impurity ∧ ¬ proposed «rav-ashi» .temple := by cases b <;> simp [leaves,proposed]
theorem noDecoder : ¬ ∃ f : Bool → Prop, ∀ c, f (leaves c true) ↔ proposed «rav-ashi» c := by
  rintro ⟨f,h⟩
  have i := h .impurity
  have t := h .temple
  simp [leaves,proposed] at i t
  exact t i

end Talmud.DepartureSignal
