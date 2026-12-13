import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 31a:5-7. Pappa gives four readings and Abaye lists the eight-day custom.
MODEL: Use the English expansion of the Hebrew mnemonics. The four readings fall on days 1, 4, 5 and 6 of the longer list.
-/
namespace Talmud.PassoverSubsequence
open Catalog

def day (v : Person) (index : Nat) :=
  if v=«abaye» ∧ index>1 then index+2 else index

theorem ordered (i j : Nat) (h : 1≤i ∧ i<j ∧ j≤4) :
    day «rav-pappa» i < day «rav-pappa» j ∧ day «abaye» i < day «abaye» j := by
  simp [day,«abaye»,«rav-pappa»]; grind

theorem distance (i j : Nat) (h : 1≤i ∧ i<j ∧ j≤4) :
    (day «abaye» j-day «abaye» i = day «rav-pappa» j-day «rav-pappa» i) ↔ 1<i := by
  simp [day,«abaye»,«rav-pappa»]; grind

end Talmud.PassoverSubsequence
