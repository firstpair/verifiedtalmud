import VerifiedTalmud.Catalog

namespace Talmud.FragmentMeasure
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 3:6:2.
MODELING: Model the concluding intact exception to the olive measure associated with Rabbi Yohanan's analogy. Treat size zero as absence. -/

def fragment (p : Person) (size : Nat) (olive : Nat) := p=«rabbi-yochanan-b-napacha» ∧ 0<size ∧ olive≤size

def adjusted (size : Nat) (olive : Nat) (intact : Prop) := 0<size ∧ (intact ∨ olive≤size)

theorem exceptionalClass (size : Nat) (olive : Nat) (intact : Prop) : ¬(fragment «rabbi-yochanan-b-napacha» size olive ↔ adjusted size olive intact) ↔ intact ∧ 0<size ∧ size<olive := by
  unfold fragment adjusted at *
  grind

theorem thresholdRecovery (size : Nat) (olive : Nat) (intact : Prop) : 0<size → ¬adjusted size olive intact → ¬intact ∧ ¬fragment «rabbi-yochanan-b-napacha» size olive ∧ size<olive := by
  unfold fragment adjusted at *
  grind

end Talmud.FragmentMeasure
