import VerifiedTalmud.Catalog

namespace Talmud.CarryingCounts
open Catalog

/- SOURCE: Shabbat 97b:4–6.
MODELING: Shmuel’s double count and the proposed single-liability alternative in the intention case. Count only obligations identified in each proposal. -/

def doubleCount (p : Person) (judah : Nat) (rabbis : Nat) := p=«shmuel-(amora)» ∧ judah=2 ∧ rabbis=1

def alternative (judah : Nat) (rabbis : Nat) := judah=1 ∧ rabbis=0

theorem sameDifference (judah : Nat) (rabbis : Nat) : doubleCount «shmuel-(amora)» judah rabbis ∨ alternative judah rabbis → judah=rabbis+1 := by
  unfold doubleCount alternative at *
  grind

theorem discriminatingDetail (judah : Nat) (rabbis : Nat) : doubleCount «shmuel-(amora)» judah rabbis ∨ alternative judah rabbis → (doubleCount «shmuel-(amora)» judah rabbis ↔ 0<rabbis) := by
  unfold doubleCount alternative at *
  grind

end Talmud.CarryingCounts
