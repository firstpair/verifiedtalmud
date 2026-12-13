import VerifiedTalmud.Catalog
/-! 3:3:1. DISPUTE Count distinct allocations for nonempty rectangular onion plots interspersed with other vegetables, separately from the mother-onion ruling. -/
namespace Talmud.OnionPlots
open Catalog

def obligations (p : Option Person) (plots count : Nat) :=
  (p = some «rabbi-yose-b-chalafta» ∧ count = plots) ∨ (p = none ∧ count = 1)

theorem agree (n : Nat) :
    (∃ k, obligations (some «rabbi-yose-b-chalafta») n k ∧ obligations none n k) ↔ n = 1 := by
  simp [obligations] <;> omega

theorem excess (n a b : Nat) (hn : n > 0)
    (ha : obligations (some «rabbi-yose-b-chalafta») n a) (hb : obligations none n b) : a - b + 1 = n := by
  simp [obligations] at ha hb
  omega

end Talmud.OnionPlots
