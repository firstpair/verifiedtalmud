import VerifiedTalmud.Catalog
/-! 18a:5–6. COMBINATION Compare the initial hand-only reading with Shmuel’s clarification, respecting Rav’s separate restriction in both. -/
namespace Talmud.NailDistinctions
open Catalog

inductive Site where | hand | foot deriving DecidableEq

def permitted (report : Option Person) (restriction : Person) (s : Site) (clippers : Bool) :=
  (report = some «shmuel-(amora)» ∨ s = .hand) ∧ (restriction = «rav» → clippers = false)

theorem symmetry (c : Bool) :
    permitted (some «shmuel-(amora)») «rav» .hand c ↔ permitted (some «shmuel-(amora)») «rav» .foot c := by
  simp [permitted]

theorem change (s : Site) (c : Bool) :
    (permitted (some «shmuel-(amora)») «rav» s c ∧ ¬ permitted none «rav» s c) ↔ (s = .foot ∧ c = false) := by
  cases s <;> cases c <;> simp [permitted]

end Talmud.NailDistinctions
