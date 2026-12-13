import VerifiedTalmud.Catalog
/-! 9b:6–8. A reported sign need not be a sufficient condition. Treat Ulla’s observation as a counterexample to a universal guarantee. -/
namespace Talmud.RainSignLimits
open Catalog

def sign (p : Person) := p = «rabbi-yochanan-b-napacha»
def episode (p : Person) : Option (Bool × Bool) := if p = «ulla» then some (true,false) else none
def compatible (rule : Bool → Bool → Prop) (p : Person) :=
  ∀ a b, episode p = some (a,b) → rule a b
theorem limit : sign «rabbi-yochanan-b-napacha» ∧ ¬ compatible (fun a b => a = true → b = true) «ulla» := by
  refine ⟨rfl,fun h => ?_⟩
  have k := h true false (by decide) rfl
  contradiction
theorem implications (r : Bool → Bool → Prop) : compatible r «ulla» ↔ r true false := by
  constructor
  · exact fun h => h true false (by decide)
  · intro h a b e; simp [episode] at e; grind

end Talmud.RainSignLimits
