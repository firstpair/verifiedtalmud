import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 8:2:2. Rav distinguishes deposit liability from a false utterance. Johanan invokes an obligation to reassure. The reply limits that obligation to a true account.
MODEL: within the five exempt events of 8:2:1, compare descriptions following an oath. The model does not classify other losses.
-/
namespace Talmud.KeeperMisreport
open Catalog

inductive Event where
  | died | injured | captured | stolen | lost
  deriving DecidableEq

def exempt (v : Person) (reported actual : Event) :=
  v=«rabbi-yochanan-b-napacha» ∨ (v=«rav» ∧ reported=actual)

theorem diagnostic (x y : Event) :
    (exempt «rabbi-yochanan-b-napacha» x y ∧ ¬exempt «rav» x y) ↔ x≠y := by
  simp [exempt,«rabbi-yochanan-b-napacha»,«rav»]

theorem jointTest (x y : Event) :
    (∃ z, exempt «rav» z x ∧ exempt «rav» z y) ↔ x=y := by
  simp [exempt,«rabbi-yochanan-b-napacha»,«rav»]

theorem distinctGrounds (payment : Event → Prop)
    (same : ∀ a b, payment a ↔ payment b) :
    ¬∃ f : Prop → Prop, ∀ x, exempt «rav» .lost x ↔ f (payment x) := by
  rintro ⟨f,h⟩
  have a := h .lost
  have b := h .stolen
  rw [propext (same .stolen .lost)] at b
  simp [exempt,«rabbi-yochanan-b-napacha»,«rav»] at a b
  grind

end Talmud.KeeperMisreport
