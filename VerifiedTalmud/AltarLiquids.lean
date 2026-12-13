import VerifiedTalmud.Catalog
/-! 83a:17–19. DISPUTE Restrict to the named materials already on the altar. Shimon’s comparison concerns the animal and its accompanying libations. -/
namespace Talmud.AltarLiquids
open Catalog

inductive Item where | animal | blood | libation deriving DecidableEq
abbrev lower (p : Person) (x : Item) := p = «rabbi-yehoshua-b-hananyah» ∧ x ≠ .animal

theorem boundary (x : Item) :
    (lower «rabbi-yehoshua-b-hananyah» x ∧ ¬lower «rabban-gamliel» x) ↔ x = .blood ∨ x = .libation := by
  cases x <;> simp [lower,show «rabban-gamliel» ≠ «rabbi-yehoshua-b-hananyah» by decide]

def separate (p : Person) (animalValid wineValid : Bool) : Option (Bool × Bool) :=
  if p = «shimon-bar-yochai» ∧ ¬(animalValid ∧ wineValid) then some (false,true) else none

theorem mismatch (a b : Bool) (h : a ≠ b) :
    separate «shimon-bar-yochai» a b = some (decide (lower «rabbi-yehoshua-b-hananyah» .animal), decide (lower «rabbi-yehoshua-b-hananyah» .libation)) := by
  cases a <;> cases b <;> first | contradiction | decide

end Talmud.AltarLiquids
