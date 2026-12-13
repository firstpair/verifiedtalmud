import VerifiedTalmud.Catalog

namespace Talmud.HeadCount
open Catalog
set_option autoImplicit false

/-! SOURCE distinct questions. The elder gives a redemption amount.
MODEL two possible placement choices without deciding either.
The arithmetic uses the per-skull explanation at 37b:1. -/
inductive Choice where | first | second deriving DecidableEq
structure Reading where
  rate : Nat
  choice : Choice

def answers (r : Reading) (asking : Person) (c : Choice) :=
  asking = «peleimu» ∧ r.choice = c
def redemption (r : Reading) (amount : Nat) := amount = 2 * r.rate

theorem recover_rate (r : Reading) :
    redemption r 10 ↔ r.rate = 5 := by
  unfold redemption
  omega

theorem amount_does_not_decide (n : Nat) :
    ∃ a b, redemption a (2*n) ∧ redemption b (2*n) ∧
      answers a «peleimu» .first ∧ answers b «peleimu» .second :=
  ⟨⟨n,.first⟩,⟨n,.second⟩,rfl,rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

theorem no_choice_from_amount :
    ¬∃ f : Nat → Choice, ∀ r, redemption r 10 → answers r «peleimu» (f 10) := by
  rintro ⟨f,h⟩
  have a := (h ⟨5,.first⟩ rfl).2
  have b := (h ⟨5,.second⟩ rfl).2
  exact (by decide : Choice.first ≠ Choice.second) (a.trans b.symm)

end Talmud.HeadCount
