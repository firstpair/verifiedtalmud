import VerifiedTalmud.Catalog

namespace Talmud.EggOutsideCount
open Catalog
set_option autoImplicit false

def dilution (e v : Nat) := (60*e≤v)

theorem total (e v : Nat) : dilution e v ↔ 61*e≤v+e := by
  unfold dilution at *
  grind

theorem miscount (e v : Nat) : (dilution e (v+e) ∧ ¬(dilution e v)) ↔ 59*e≤v ∧ v<60*e := by
  unfold dilution at *
  grind

end Talmud.EggOutsideCount
