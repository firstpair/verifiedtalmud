import VerifiedTalmud.Catalog
/-! 56b:1. Use the order from 56a, descent into the vat, floating of seeds and clearing in barrels. Rava declines the special distinction for libation wine. Number stages from zero. Compare onset only, assuming the status persists once reached. -/
namespace Talmud.RavasThreeWineThresholds
open Catalog

def words : List String := ["ולרבא", "דלא", "שאני", "ליה", "מוקים", "ליה", "כתלתא", "תנאי:"]

inductive Stage where | vat | floating | barrels deriving DecidableEq
open Stage
abbrev reached (s : Stage) (now : Nat) := (match s with | vat => 0 | floating => 1 | barrels => 2) ≤ now

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["ולרבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 8 = ["ולרבא", "דלא", "שאני", "ליה", "מוקים", "ליה", "כתלתא", "תנאי:"]) ∧
    (reached vat 0 ∧ ¬ reached floating 0 ∧ reached floating 1 ∧ ¬ reached barrels 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 4).take 4 = ["מוקים", "ליה", "כתלתא", "תנאי:"]) ∧
    ((reached vat n ∧ reached floating n ∧ reached barrels n) ↔ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [reached] <;> omega

end Talmud.RavasThreeWineThresholds
