import VerifiedTalmud.Catalog

namespace Talmud.FridayRemembrance
open Catalog

/- SOURCE: Megillah 30a:16–17.
MODELING: Compare reading dates with an unwalled observance on Friday and a walled observance on the next day. Model Rav's no-later-than concern and Shmuel's allowance for concurrence in the walled case. -/

def early (p : Person) (day : Nat) (festival : Nat) := p=rav ∧ day≤festival

def laterLimit (p : Person) (day : Nat) (festival : Nat) := p=«shmuel-(amora)» ∧ day≤festival+1

theorem onlyAddedDay (day : Nat) (festival : Nat) : laterLimit «shmuel-(amora)» day festival ∧ ¬early rav day festival ↔ day=festival+1 := by
  unfold early laterLimit at *
  grind

theorem previousSabbath (day : Nat) (festival : Nat) : day+6=festival → early rav day festival ∧ laterLimit «shmuel-(amora)» day festival ∧ ¬early rav (day+7) festival ∧ laterLimit «shmuel-(amora)» (day+7) festival := by
  unfold early laterLimit at *
  grind

end Talmud.FridayRemembrance
