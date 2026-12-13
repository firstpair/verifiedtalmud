import VerifiedTalmud.Catalog

/-!
SOURCE: Meilah 8b:3-4. Rava assigns different rabbinic ranks to Abba Shaul and Rabbi Meir for one who has immersed that day.
MODEL: Use rank one versus two as starting points and increment by one per successive food contact. Compare through a stipulated fourth-degree endpoint only, not ordinary produce.
-/
namespace Talmud.SacralContactRanks
open Catalog

def test (v : Person) (n r : Nat) := (v=«abba-shaul» ∧ r=1+n ∨ v=«rabbi-meir» ∧ r=2+n) ∧ r≤4

theorem criterion (n x z : Nat) (h : test «abba-shaul» n x) (q : test «rabbi-meir» n z) :
    x+1=z ∧ n≤2 := by
  simp [test,«abba-shaul»,«rabbi-meir»] at * <;> grind

theorem boundary (n : Nat) :
    test «abba-shaul» n 4 ∧ ¬test «rabbi-meir» n 4 ↔ n=3 := by
  simp [test,«abba-shaul»,«rabbi-meir»] at * <;> grind

end Talmud.SacralContactRanks
