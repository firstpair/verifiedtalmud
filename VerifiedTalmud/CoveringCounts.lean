import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 28a:4. Rabbi Yehuda distinguishes two coverings while Rabbi Nehemiah describes one.
MODEL: Model the number of layers in repeated copies of each description, without identifying the material.
-/
namespace Talmud.CoveringCounts
open Catalog

def test (v : Person) (copies layers : Nat) := layers=(if v=«rabbi-yehudah-b-ilai» then 2*copies else copies)

theorem difference (c a b : Nat) (h : test «rabbi-yehudah-b-ilai» c a) (k : test «rabbi-nehemiyah» c b) :
    a-b=c ∧ a=2*b := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-nehemiyah»] at * <;> omega

theorem inverse (a c l : Nat) (h : test «rabbi-yehudah-b-ilai» a l) (k : test «rabbi-nehemiyah» c l) :
    c=2*a ∧ (a=c ↔ l=0) := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-nehemiyah»] at * <;> omega

end Talmud.CoveringCounts
