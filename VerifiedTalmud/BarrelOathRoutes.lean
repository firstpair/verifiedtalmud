import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 82b:4. Rabbi Meir and Rabbi Yehuda assign different consequences for a broken barrel carried for pay.
MODEL: Count paid and unpaid custodians in separate identical incidents with valid oaths available. Partition them between the oath route and payment. Rabbi Eliezer’s doubt remains separate.
-/
namespace Talmud.BarrelOathRoutes
open Catalog

def test (v : Person) (p u o s : Nat) := (v=«rabbi-meir» ∧ o=p+u ∧ s=0 ∨ v=«rabbi-yehudah-b-ilai» ∧ o=u ∧ s=p)

theorem criterion (p u o s : Nat) (h : test «rabbi-meir» p u o s ∨ test «rabbi-yehudah-b-ilai» p u o s) :
    o+s=p+u ∧ s≤p := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (p u o s x y : Nat) (h : test «rabbi-meir» p u o s) (k : test «rabbi-yehudah-b-ilai» p u x y) :
    o-x=y-s ∧ (o=x ↔ p=0) := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.BarrelOathRoutes
