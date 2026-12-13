import VerifiedTalmud.Catalog

namespace Talmud.FullTammuz
open Catalog

/- SOURCE: Pesachim 77a:1–2.
MODELING: Abaye’s full Tammuz is modeled as thirty rather than twenty-nine days. Count elapsed days across the entire month with fixed contributions before and after. No secular dates. -/

def spanDays (p : Person) (before afterDays : Nat) := before+(if p=abaye then 30 else 29)+afterDays

theorem increase (b a : Nat) : spanDays abaye b a=(b+29+a)+1 := by
  simp [spanDays]; omega

theorem inverse (b a t : Nat) : spanDays abaye b a=t ↔ b+a+30=t := by
  simp [spanDays]; omega

end Talmud.FullTammuz
