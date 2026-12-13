import VerifiedTalmud.Catalog
/-! 83a:6. SOURCE Rami bar Rav Yeiva on displacement. MODELING two pans of equal leverage. The reverse case continues at 83b:1. No conclusion for a tie about ritual status. -/
namespace Talmud.YeivaBalance
open Catalog

def tips (speaker : Person) (left right : Nat) := speaker = «the-babylonian-rebbi-immi» ∧ right < left

theorem ballast (a b extra : Nat) :
    tips «the-babylonian-rebbi-immi» (a+extra) (b+extra) ↔ tips «the-babylonian-rebbi-immi» a b := by simp [tips]

theorem crossing (a b k : Nat) : ¬ tips «the-babylonian-rebbi-immi» a b ∧ tips «the-babylonian-rebbi-immi» (a+k) b ↔
    a ≤ b ∧ b-a < k := by
  simp [tips]
  omega

theorem equilibrium (a b : Nat) : ¬ tips «the-babylonian-rebbi-immi» a b ∧ ¬ tips «the-babylonian-rebbi-immi» b a ↔ a = b := by
  simp [tips]
  omega

end Talmud.YeivaBalance
