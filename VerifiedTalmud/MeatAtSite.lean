import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 7:11:3. Rabbi Yoḥanan and Reish Lakish require meat on the bone and at the break. The subsequent qualification distinguishes liability from permission.
MODEL: Use positive integer amounts at the site and elsewhere. Test only the necessary local condition, without importing an olive threshold from the translation.
-/
namespace Talmud.MeatAtSite
open Catalog

def test (v : Person) (site other : Nat) := (v=«rabbi-yochanan-b-napacha» ∨ v=«rabbi-shimon-b-lakish») ∧ 0<site+other ∧ 0<site

theorem gap (a b : Nat) :
    (0<a+b ∧ ¬test «rabbi-yochanan-b-napacha» a b) ↔ a=0 ∧ 0<b := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> omega

theorem transfer (a b n : Nat) (h : n≤a) :
    test «rabbi-shimon-b-lakish» (a-n) (b+n) ↔ n<a := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> omega

end Talmud.MeatAtSite
