import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 111b:16-18. Rabbi Yoḥanan tests whether nine towns from two tribes imply a shared town. Reish Lakish allows four and five.
MODEL: Count contributions in half-town units, requiring whole towns under the nonsplitting response.
-/
namespace Talmud.NineCities
open Catalog

def test (v : Person) (leftPart rightPart : Nat) := leftPart+rightPart=18 ∧ (v=«rabbi-yochanan-b-napacha» ∨ leftPart%2=0 ∧ rightPart%2=0)

theorem equal (n : Nat) :
    (test «rabbi-yochanan-b-napacha» n n ∧ ¬test «rabbi-shimon-b-lakish» n n) ↔ n=9 := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> omega

theorem nearest (a b : Nat) (h : test «rabbi-shimon-b-lakish» a b) (k : a≤b) :
    2≤b-a ∧ (b-a=2 ↔ a=8 ∧ b=10) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> omega

end Talmud.NineCities
