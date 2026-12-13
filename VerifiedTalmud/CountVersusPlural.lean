import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 8b:7. Judah and Rabbi agree on bare comparison but differ when a number is specified.
MODEL: Restrict to singular language, excluding explicit plural terms. Compare number of distinct periods, not their duration.
-/
namespace Talmud.CountVersusPlural
open Catalog

def periods (v : Person) (numbered : Bool) (n : Nat) :=
  if v=«rabbi-yehudah-b-ilai» ∧ numbered then n else 1

theorem isolate (b : Bool) (n : Nat) (h : n>0) :
    periods «rabbi-yehudah-b-ilai» b n ≠ periods «rabi» b n ↔ b=true ∧ 1<n := by
  cases b <;> simp [periods,«rabbi-yehudah-b-ilai»,«rabi»] <;> omega

theorem sensitivity (a b : Nat) :
    (periods «rabbi-yehudah-b-ilai» true a = periods «rabbi-yehudah-b-ilai» true b ↔ a=b) ∧ periods «rabi» true a = periods «rabi» true b := by
  simp [periods,«rabbi-yehudah-b-ilai»,«rabi»]

end Talmud.CountVersusPlural
