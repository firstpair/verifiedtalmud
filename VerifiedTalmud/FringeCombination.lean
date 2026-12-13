import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 41b:12-15. Rav Pappa combines the four strings and four-finger hanging length with attachment within three.
MODEL: Compare prescribed numbers as exact, treating within as inclusive in fingerbreadths. This is a comparison of reported specifications.
-/
namespace Talmud.FringeCombination
open Catalog

def spec (v : Person) (strings gap loose : Nat) :=
  strings=(if v=«rav-yehudah-b-yechezkel» then 3 else 4) ∧
  gap≤(if v=«rav-huna» then 4 else 3) ∧ loose=strings

theorem restriction (s g l : Nat) :
    spec «rav-pappa» s g l ↔ spec «rav-huna» s g l ∧ g≠4 := by
  simp [spec,«rav-pappa»,«rav-huna»,«rav-yehudah-b-yechezkel»]; omega

theorem change (s g l : Nat) (h : spec «rav-yehudah-b-yechezkel» s g l) (a b : Nat) :
    spec «rav-pappa» (s+a) g (l+b) ↔ a=1 ∧ b=1 := by
  simp [spec,«rav-pappa»,«rav-huna»,«rav-yehudah-b-yechezkel»] at *; omega

end Talmud.FringeCombination
