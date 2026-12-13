import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 6:3:3. Rabbi Abba bar Mamal and Rabbi Ila raise a seven-day restart as distinct from thirty and the reply considers neither.
MODEL: Treat these as hypothetical full restart periods following the same date. Do not resolve the subsequent textual difficulty.
-/
namespace Talmud.RestartAlternatives
open Catalog

def test (v : Person) (d r t : Nat) := (v=«rebbi-abba-b-rebbi-mamal» ∨ v=«rabbi-ila-jerusalem») ∧ d+r≤t

theorem criterion (d t : Nat) :
    test «rebbi-abba-b-rebbi-mamal» d 0 t ∧ ¬test «rabbi-ila-jerusalem» d 7 t ↔ d≤t ∧ t<d+7 := by
  simp [test,«rebbi-abba-b-rebbi-mamal»,«rabbi-ila-jerusalem»] at * <;> grind

theorem boundary (d t : Nat) (h : test «rabbi-ila-jerusalem» d 7 t) (q : ¬test «rebbi-abba-b-rebbi-mamal» d 30 t) :
    7≤t-d ∧ t-d<30 ∧ 30-(t-d)≤23 := by
  simp [test,«rebbi-abba-b-rebbi-mamal»,«rabbi-ila-jerusalem»] at * <;> grind

end Talmud.RestartAlternatives
