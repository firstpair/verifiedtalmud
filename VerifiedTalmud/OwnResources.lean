import VerifiedTalmud.Catalog

namespace Talmud.OwnResources
open Catalog

/- SOURCE: Chullin 22a:8.
MODELING: Hisda’s funding argument excludes public funds and second tithe. Assume the remainder comes from the owner’s ordinary funds and all quantities are nonnegative. -/

def ownResources (p : Person) (own : Nat) (publicPart : Nat) (tithe : Nat) := p=«rav-chisda» ∧ (own+publicPart+tithe=own)

theorem criterion (own : Nat) (publicPart : Nat) (tithe : Nat) : ownResources «rav-chisda» own publicPart tithe ↔ publicPart=0 ∧ tithe=0 := by
  unfold ownResources at *
  grind

theorem consequence (own : Nat) (publicPart : Nat) (tithe : Nat) (a b c : Nat) : ownResources «rav-chisda» (own+a) (publicPart+b) (tithe+c) ↔ ownResources «rav-chisda» own publicPart tithe ∧ ownResources «rav-chisda» a b c := by
  unfold ownResources at *
  grind

end Talmud.OwnResources
