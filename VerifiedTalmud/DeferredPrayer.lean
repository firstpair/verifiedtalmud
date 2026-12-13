import VerifiedTalmud.Catalog

namespace Talmud.DeferredPrayer
open Catalog

/- SOURCE: Berakhot 26a:15–20.
MODELING: Single missed prayer followed by its immediate successor. Distinguish day boundary from deliberate omission. Hebrew numbering includes the chapter closing formula. -/

def compensate (p : Person) (error : Prop) (recitations : Nat) :=
  p = «rabbi-yochanan-b-napacha» ∧
  ((error ∧ recitations = 2) ∨ (¬ error ∧ recitations = 1))

theorem crossing (err sameDay : Prop) :
    (compensate «rabbi-yochanan-b-napacha» err 2 ∧ ¬ (err ∧ sameDay)) ↔
    err ∧ ¬ sameDay := by
  simp [compensate]
  <;> grind

theorem determined (err : Prop) (x y : Nat)
    (a : compensate «rabbi-yochanan-b-napacha» err x)
    (b : compensate «rabbi-yochanan-b-napacha» err y) : x=y := by
  unfold compensate at *
  grind

end Talmud.DeferredPrayer
