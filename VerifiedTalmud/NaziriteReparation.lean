import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 20a:8. Rabbi Yehuda requires observance matching days violated. Rabbi Yose allows thirty in a long term.
MODEL: Restrict to a long naziriteship with at least thirty days violated. Model eligibility for consideration, without assuming release.
-/
namespace Talmud.NaziriteReparation
open Catalog

def heard (v : Person) (violated observed : Nat) :=
  (if v=«rabbi-yose-b-chalafta» then 30 else violated)≤observed

theorem interval (n d : Nat) :
    (heard «rabbi-yose-b-chalafta» n d ∧ ¬heard «rabbi-yehudah-b-ilai» n d) ↔ 30≤d ∧ d<n := by
  simp [heard,«rabbi-yose-b-chalafta»,«rabbi-yehudah-b-ilai»]

theorem saved (n k : Nat) (_h : 30≤n) :
    (∀ d, heard «rabbi-yose-b-chalafta» n d → heard «rabbi-yehudah-b-ilai» n (d+k)) ↔ n-30≤k := by
  simp [heard,«rabbi-yose-b-chalafta»,«rabbi-yehudah-b-ilai»]; constructor
  · intro p; have e := p 30 (by decide); omega
  · intro d a b; omega

end Talmud.NaziriteReparation
