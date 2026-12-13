import VerifiedTalmud.Catalog

namespace Talmud.DischargeComparison
open Catalog

/- SOURCE: Megillah 8a:9–10.
MODELING: Two or three observations with the same seven-day count and surface status. The offering distinguishes them. -/

def status (count : Nat) (days : Nat) (offering : Prop) (surfaces : Prop) := (count=2 ∨ count=3) ∧ days=7 ∧ surfaces ∧ (offering ↔ count=3)

theorem noOffering (count : Nat) (days : Nat) (offering : Prop) (surfaces : Prop) : status count days offering surfaces → (¬offering ↔ count=2 ∧ days=7) := by
  unfold status at *
  grind

theorem insufficientIndicators (days : Nat) (surfaces : Prop) : days=7 → surfaces → status 2 days False surfaces ∧ status 3 days True surfaces := by
  unfold status at *
  grind

end Talmud.DischargeComparison
