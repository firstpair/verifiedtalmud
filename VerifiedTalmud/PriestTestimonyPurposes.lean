import VerifiedTalmud.Catalog
/-! 24a:7. DISPUTE Each man attests to his fellow. Count the supporting witnesses per claimant, with no self-testimony. -/
namespace Talmud.PriestTestimonyPurposes
open Catalog

def needed (p : Option Person) (marriage : Bool) :=
  if p = some «rabbi-yehudah-b-ilai» ∨ marriage = true then 2 else 1

theorem disagreement (m : Bool) (w : Nat) :
    (needed none m ≤ w ∧ w < needed (some «rabbi-yehudah-b-ilai») m) ↔ m = false ∧ w = 1 := by
  cases m <;> simp [needed] <;> omega

theorem outsiders (extra : Nat) (m : Bool) :
    needed (some «rabbi-yehudah-b-ilai») m ≤ 1+extra ↔ 0 < extra := by
  simp [needed]; omega

end Talmud.PriestTestimonyPurposes
