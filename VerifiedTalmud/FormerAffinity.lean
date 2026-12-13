import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 27b:12. Rabbi Yehuda retains the affinity after the daughter’s death if the former son-in-law has children by her.
MODEL: Restrict to this affinity only and count surviving children by that marriage.
-/
namespace Talmud.FormerAffinity
open Catalog

def test (v : Person) (children : Nat) := v=«rabbi-yehudah-b-ilai» ∧ 0<children

theorem loss (c k : Nat)  :
    ¬test «rabbi-yehudah-b-ilai» (c-k) ↔ c≤k := by
  simp [test] at * <;> omega

theorem records (a b : Nat) :
    test «rabbi-yehudah-b-ilai» (a+b) ↔ test «rabbi-yehudah-b-ilai» a ∨ test «rabbi-yehudah-b-ilai» b := by
  simp [test] at * <;> omega

end Talmud.FormerAffinity
