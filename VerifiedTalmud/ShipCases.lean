import VerifiedTalmud.Catalog

namespace Talmud.ShipCases
open Catalog

/- SOURCE: Jerusalem Talmud Sukkah 2:4:1–2.
MODELING: Use land, sailing and harbor as exhaustive cases. Distinguish the stated disagreement at sea from the additional assumptions that the Mishnah addresses an afloat and undisputed case. The two opinions are deliberately unordered. -/

inductive Site where | land | sailing | harbor
open Site
abbrev Vote := Person → Site → Prop
def disputed (v : Vote) (s : Site) :=
  ¬ (v «rabbi-elazar-b-azaryah» s ↔ v Person.akiva s)

theorem narrow (v : Vote) (x : Site)
    (sea : ¬ (v «rabbi-elazar-b-azaryah» sailing ↔ v Person.akiva sailing))
    (agree : ¬ disputed v x) (afloat : x ≠ land) : x = harbor := by
  cases x with
  | land => contradiction
  | sailing => exact False.elim (agree sea)
  | harbor => rfl

theorem landCase (v : Vote) (allPermit : ∀ p, v p land) :
    ¬ disputed v land ∧ v «rabbi-elazar-b-azaryah» land ∧ v Person.akiva land ∧ land ≠ harbor := by
  simp [disputed,allPermit]

def model (winner : Person) : Vote := fun p s => s ≠ sailing ∨ p = winner

theorem undetermined :
    disputed (model Person.akiva) sailing ∧
    disputed (model «rabbi-elazar-b-azaryah») sailing ∧
    (∀ p, model Person.akiva p harbor ∧ model «rabbi-elazar-b-azaryah» p harbor) ∧
    (∀ p, model Person.akiva p land ∧ model «rabbi-elazar-b-azaryah» p land) ∧
    ¬model Person.akiva «rabbi-elazar-b-azaryah» sailing ∧
    model «rabbi-elazar-b-azaryah» «rabbi-elazar-b-azaryah» sailing := by
  have h : Person.akiva ≠ «rabbi-elazar-b-azaryah» := by decide
  simp [disputed,model,h,Ne.symm h]

end Talmud.ShipCases
