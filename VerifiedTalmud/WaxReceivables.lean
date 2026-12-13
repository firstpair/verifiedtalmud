import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 63b:10-11. Naḥman distinguishes wax on hand from credit requiring collection when five units are promised at the ordinary price of four.
MODEL: Model a batch as covered when all five promised units are present. Contrast the rejected counting of uncollected stock. Other sale conditions held fixed.
-/
namespace Talmud.WaxReceivables
open Catalog

def covered (v : Option Person) (batches stock owed : Nat) :=
  5*batches ≤ stock + if v=some «rav-nachman-b-yaakov» then 0 else owed

theorem credit (n s o : Nat) :
    covered none n s o ∧ ¬covered (some «rav-nachman-b-yaakov») n s o ↔ 0<5*n-s ∧ 5*n-s≤o := by
  simp [covered]; omega

theorem conversion (n s o x : Nat) (_h : x≤o) :
    covered (some «rav-nachman-b-yaakov») n (s+x) (o-x) ↔ 5*n-s≤x := by
  simp [covered]; omega

end Talmud.WaxReceivables
