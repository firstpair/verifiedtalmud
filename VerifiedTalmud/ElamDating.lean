import VerifiedTalmud.Catalog

namespace Talmud.ElamDating
open Catalog

/- SOURCE: Avodah Zarah 10a:1.
MODELING: Rav Nahman’s inclusive Greek era counts six additional years. Compare an apparent delay using ordinary reckoning. -/

def scribe (p : Person) (standard : Nat) (written : Nat) := p=«rav-nachman-b-yaakov» ∧ written=standard+6

theorem apparentDelay (standard : Nat) (written : Nat) (delay : Nat) : scribe «rav-nachman-b-yaakov» standard written → (standard+delay=written ↔ delay=6) := by
  unfold scribe at *
  grind

theorem orderPreserved (standard : Nat) (written : Nat) (delay : Nat) : scribe «rav-nachman-b-yaakov» standard written → (written<delay+6 ↔ standard<delay) := by
  unfold scribe at *
  grind

end Talmud.ElamDating
