import VerifiedTalmud.Catalog
/-! 4a:3. SOURCE one eating from each of the three categories in one lapse. MODELING distinct categories present as zero or one. Compare counts only. -/
namespace Talmud.FatCategories
open Catalog

def tally (view : Option Person) (kinds : Nat) :=
  if view = some «rabbi-yishmael-b-elisha» then kinds else min 1 kinds

theorem coincidence (k : Nat) : tally (some «rabbi-yishmael-b-elisha») k = tally none k ↔ k ≤ 1 := by
  simp [tally]
  omega

theorem excess (k : Nat) (h : k ≤ 3) :
    tally (some «rabbi-yishmael-b-elisha») k ≤ tally none k + 2 ∧
    (tally (some «rabbi-yishmael-b-elisha») k = tally none k + 2 ↔ k = 3) := by
  simp [tally]
  omega

theorem combine (a b : Nat) (x : 0 < a) (y : 0 < b) :
    tally (some «rabbi-yishmael-b-elisha») (a+b) = tally (some «rabbi-yishmael-b-elisha») a + tally (some «rabbi-yishmael-b-elisha») b ∧
    tally none (a+b) < tally none a + tally none b := by
  simp [tally]
  omega

end Talmud.FatCategories
