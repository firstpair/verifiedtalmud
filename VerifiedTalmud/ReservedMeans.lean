import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 114a:2-5. Rabbi Yoḥanan allows provision for necessities on a Temple pledge. Rabbi Yirmeya reports the rival inference from an ordinary debt.
MODEL: Model a fixed reserve deducted before paying up to the pledged amount.
-/
namespace Talmud.ReservedMeans
open Catalog

def test (v : Person) (assets reserve pledge : Nat) := min pledge (assets-(if v=«rabbi-yochanan-b-napacha» then reserve else 0))

theorem difference (a r p : Nat) :
    test «rabbi-yochanan-b-napacha» a r p<test «rabbi-yirmeyah» a r p ↔ 0<a ∧ 0<r ∧ a-r<p := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yirmeyah»] at * <;> omega

theorem short (a r p : Nat) (h : a≤p) :
    test «rabbi-yirmeyah» a r p-test «rabbi-yochanan-b-napacha» a r p=min a r := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yirmeyah»] at * <;> omega

end Talmud.ReservedMeans
