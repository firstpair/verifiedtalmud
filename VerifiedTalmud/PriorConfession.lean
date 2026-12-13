import VerifiedTalmud.Catalog

namespace Talmud.PriorConfession
open Catalog

/- SOURCE: Bava Kamma 64b:11.
MODELING: Rav’s cited exemption requires an admission preceding witnesses. Test strict timing, with all requirements for a qualifying admission assumed. -/

def priorConfession (p : Person) (admit : Nat) (witnesses : Nat) := p=rav ∧ (admit<witnesses)

theorem criterion (admit : Nat) (witnesses : Nat) (h : priorConfession rav admit witnesses) (n : Nat) : priorConfession rav (admit+n) witnesses ↔ n<witnesses-admit := by
  unfold priorConfession at *
  grind

theorem consequence (admit : Nat) (witnesses : Nat) (t : Nat) : priorConfession rav admit (min witnesses t) ↔ priorConfession rav admit witnesses ∧ priorConfession rav admit t := by
  unfold priorConfession at *
  grind

end Talmud.PriorConfession
