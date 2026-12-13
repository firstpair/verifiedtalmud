import VerifiedTalmud.Catalog
/-! 3:9:1. DISPUTE numerical reading of the phrase forty. MODELING the two conventions at an arbitrary positive numeral, then instantiate the source. -/
namespace Talmud.JudahNumeral
open Catalog

def count (teacher : Option Person) (n : Nat) := if teacher = some «rabbi-yehudah-b-ilai» then n else n - 1

theorem gap (n : Nat) (h : 0 < n) : count none n + 1 = count (some «rabbi-yehudah-b-ilai») n := by
  simp [count]
  omega

theorem recover (v : Option Person) (n : Nat) (h : 0 < n) : count v n = n ↔ v = some «rabbi-yehudah-b-ilai» := by
  unfold count
  split <;> grind

theorem quoted : count none 40 = 39 ∧ count (some «rabbi-yehudah-b-ilai») 40 = 40 := by decide

end Talmud.JudahNumeral
