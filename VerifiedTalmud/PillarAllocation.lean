import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 10:1:4. Rabbi Zeira places support on the lower dweller. The builders assign foundation work to both.
MODEL: Compare a full lower allocation with positive shares for both on a common hypothetical integral bill. The passage does not specify amounts or resolve all sites.
-/
namespace Talmud.PillarAllocation
open Catalog

def test (v : Person) (total lower : Nat) := v=«rav-zera» ∧ lower=total
def shared (total lower : Nat) := 0<lower ∧ lower<total

theorem transfer (n l k : Nat) (h : test «rav-zera» n l) :
    shared n (l-k) ↔ 0<k ∧ k<n := by
  simp [test,shared] at * <;> omega

theorem uniqueSplit (n l : Nat) (h : test «rav-zera» n l) (k : 2≤n) :
    (∀ x, shared n x → x+x=l) ↔ n=2 := by
  constructor
  · intro f; have e:=f 1 (by unfold shared; omega); unfold test at h; omega
  · intro e x r; unfold shared at r; unfold test at h; omega

end Talmud.PillarAllocation
