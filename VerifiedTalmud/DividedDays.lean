import VerifiedTalmud.Catalog

namespace Talmud.DividedDays
open Catalog
set_option autoImplicit false

def unified (p : Person) (a b : Nat) := p=«rabbi-yose-b-chalafta» ∧ (a=b)

theorem town (a b : Nat) (x : unified «rabbi-yose-b-chalafta» a b) : (a=0 ↔ b=0) ∧ ¬(a=1 ∧ b=2) := by
  unfold unified at *
  grind

theorem switch (a b : Nat) (x : ¬ unified «rabbi-yose-b-chalafta» a b) (c : Nat) : ¬(unified «rabbi-yose-b-chalafta» a c ∧ unified «rabbi-yose-b-chalafta» c b) ∧ ¬ unified «rabbi-yose-b-chalafta» b a := by
  unfold unified at *
  grind

end Talmud.DividedDays
