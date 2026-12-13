import VerifiedTalmud.Catalog

namespace Talmud.BullRamRoles
open Catalog

/- SOURCE: Yoma 3b:6.
MODELING: Rav Ashi’s pair of roles among the named festival examples. Bull is either sin or burnt offering in this comparison. -/

def analogous (p : Person) (bullBurnt : Prop) (ramBurnt : Prop) := p=«rav-ashi» ∧ ¬bullBurnt ∧ ramBurnt

theorem roleReversal (bullBurnt : Prop) (ramBurnt : Prop) : analogous «rav-ashi» bullBurnt ramBurnt → ¬analogous «rav-ashi» ramBurnt bullBurnt := by
  unfold analogous at *
  grind

theorem commonRam (bullBurnt : Prop) (ramBurnt : Prop) : ramBurnt → (analogous «rav-ashi» bullBurnt ramBurnt ↔ ¬bullBurnt) := by
  unfold analogous at *
  grind

end Talmud.BullRamRoles
