import VerifiedTalmud.Catalog

namespace Talmud.TempleDelays
open Catalog
set_option autoImplicit false

/- Abstract the two objections by independent nonnegative burdens.
   Each policy minimizes only its own stated concern, allowing ties. -/
def preferred (p : Person) (delayA spreadA delayB spreadB : Nat) :=
  if p = «rabbi-yohanan-b-berokah» then delayA ≤ delayB else spreadA ≤ spreadB

theorem incompatible (a b c d : Nat) :
    preferred «rabbi-yohanan-b-berokah» a b c d ∧ ¬preferred «rabbi-yohanan-b-berokah» c d a b ∧
    preferred «rabbi-yehudah-b-ilai» c d a b ∧ ¬preferred «rabbi-yehudah-b-ilai» a b c d ↔ a<c ∧ d<b := by
  simp [preferred,show «rabbi-yehudah-b-ilai» ≠ «rabbi-yohanan-b-berokah» by decide]
  omega

theorem common_choice (a b c d : Nat) :
    (preferred «rabbi-yohanan-b-berokah» a b c d ∧ preferred «rabbi-yehudah-b-ilai» a b c d ∨
     preferred «rabbi-yohanan-b-berokah» c d a b ∧ preferred «rabbi-yehudah-b-ilai» c d a b) ↔
      ¬(a<c ∧ d<b ∨ c<a ∧ b<d) := by
  simp [preferred,show «rabbi-yehudah-b-ilai» ≠ «rabbi-yohanan-b-berokah» by decide]
  omega

end Talmud.TempleDelays
