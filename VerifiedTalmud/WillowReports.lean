import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sukkah 4:3:3. Rav Sheshet and Rav Nahman bar Jacob are paired without assigning one and three to either by name.
MODEL: Complete leafy branches counted in whole units. Each assignment is possible in this paragraph.
-/
namespace Talmud.WillowReports
open Catalog

def accepts (v : Person) ( strictForSheshet : Bool) (n : Nat) :=
  if (v=«rav-sheshet» ↔ strictForSheshet=true) then 3≤n else 1≤n

theorem sensitive (n : Nat) :
    ¬ (accepts «rav-sheshet» true n ↔ accepts «rav-sheshet» false n) ↔ n=1 ∨ n=2 := by
  simp [accepts]; omega

theorem robust (n : Nat) :
    (∀ s, accepts «rav-sheshet» s n) ↔ 3≤n := by
  simp [Bool.forall_bool, accepts]; omega

end Talmud.WillowReports
