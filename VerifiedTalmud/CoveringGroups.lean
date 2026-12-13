import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 86b:7. Rabbi Yehuda distinguishes covering for the two kinds at one site.
MODEL: One block per kind, animals before birds. Count covering obligations without drawing conclusions about blessings.
-/
namespace Talmud.CoveringGroups
open Catalog

def test (v : Person) (animals birds : Nat) := if v=«rabbi-yehudah-b-ilai» then min 1 animals + min 1 birds else min 1 (animals+birds)

theorem difference (a b : Nat) :
    min 1 (a+b)<test «rabbi-yehudah-b-ilai» a b ↔ 0<a ∧ 0<b := by
  simp [test] at * <;> omega

theorem marginal (a b : Nat) :
    test «rabbi-yehudah-b-ilai» a (b+1)=test «rabbi-yehudah-b-ilai» a b+1 ↔ b=0 := by
  simp [test] at * <;> omega

end Talmud.CoveringGroups
