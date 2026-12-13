import VerifiedTalmud.Catalog

namespace Talmud.CarmelDescent
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 1:1:13.
MODELING: Samuel reports Hanina’s presumption for the shortcut alone. As a timing model assume completion by the available daylight suffices, with no inference of night from lack of a presumption. -/

def possibleContrast (p : Person) (shortTime : Nat) (roadTime : Nat) (daylight : Nat) := p=«rebbi-samuel-b-hiyya-b-jehudah» ∧ shortTime≤daylight ∧ daylight<roadTime

theorem routeCriterion (shortTime : Nat) (roadTime : Nat) : (∃ daylight, possibleContrast «rebbi-samuel-b-hiyya-b-jehudah» shortTime roadTime daylight) ↔ shortTime<roadTime := by
  unfold possibleContrast
  constructor
  · grind
  · intro h; exact ⟨shortTime,rfl,Nat.le_refl _,h⟩

theorem noReversal (shortTime : Nat) (roadTime : Nat) (daylight : Nat) : possibleContrast «rebbi-samuel-b-hiyya-b-jehudah» shortTime roadTime daylight → ¬possibleContrast «rebbi-samuel-b-hiyya-b-jehudah» roadTime shortTime daylight := by
  unfold possibleContrast at *
  grind

end Talmud.CarmelDescent
