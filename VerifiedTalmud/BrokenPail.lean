import VerifiedTalmud.Catalog

namespace Talmud.BrokenPail
open Catalog

/- SOURCE: Bava Metzia 97a:3.
MODELING: Pappa asks the borrower for witnesses to unchanged use. Model the stated route to exemption, not every defense. -/

def brokenPail (p : Person) (same : Prop) (testimony : Prop) := p=«rav-pappa» ∧ (same ∧ testimony)

theorem criterion (same : Prop) (testimony : Prop) : same ∧ ¬brokenPail «rav-pappa» same testimony ↔ same ∧ ¬testimony := by
  unfold brokenPail at *
  grind

theorem consequence (same : Prop) (testimony : Prop) (other : Prop) : brokenPail «rav-pappa» same (testimony ∨ other) ↔ brokenPail «rav-pappa» same testimony ∨ brokenPail «rav-pappa» same other := by
  unfold brokenPail at *
  grind

end Talmud.BrokenPail
