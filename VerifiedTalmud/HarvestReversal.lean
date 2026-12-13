import VerifiedTalmud.Catalog

namespace Talmud.HarvestReversal
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 8:5:1.
MODELING: Model Simeon’s contrasting allocations using the same two hypothetical inventories at entry and exit. This comparison does not assume that a particular harvest survives throughout the marriage. -/

def husband (p : Person) (entry : Bool) (attached cut : Nat) :=
  if p = «shimon-bar-yochai» then (if entry then attached else cut) else 0

theorem sum (a b : Nat) :
    husband «shimon-bar-yochai» true a b + husband «shimon-bar-yochai» false a b = a+b := by
  simp [husband]

theorem shift (a b n : Nat) (h : n≤a) :
    husband «shimon-bar-yochai» true (a-n) (b+n) + n = husband «shimon-bar-yochai» true a b ∧
    husband «shimon-bar-yochai» false (a-n) (b+n) = husband «shimon-bar-yochai» false a b + n := by
  simp [husband]
  omega

theorem equalized (a b n : Nat) (h : n≤a) :
    husband «shimon-bar-yochai» true (a-n) (b+n) = husband «shimon-bar-yochai» false (a-n) (b+n)
    ↔ a=b+2*n := by
  simp [husband]
  omega

end Talmud.HarvestReversal
