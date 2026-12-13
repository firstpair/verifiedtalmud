import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 1:1:24. Abun bar Bisna transmits Jonathan of Bet Guvrin’s paternal-house reading of dwelling.
MODEL: Use identifiers for paternal houses. Test the brotherhood requirement alone among otherwise related men, without identifying a literal shared residence.
-/
namespace Talmud.PaternalHouseInference
open Catalog

def test (v : Person) (left right : Nat) := (v=«rebbi-abun-b-bisna» ∨ v=«rebbi-jonathan-from-bet-gubrin») ∧ left=right

theorem criterion (a b c : Nat) (h : test «rebbi-abun-b-bisna» a b) (k : test «rebbi-jonathan-from-bet-gubrin» b c) :
    test «rebbi-abun-b-bisna» a c ∧ test «rebbi-jonathan-from-bet-gubrin» c a := by
  simp [test,«rebbi-abun-b-bisna»,«rebbi-jonathan-from-bet-gubrin»] at * <;> grind

theorem boundary (a b c : Nat) (h : a≠c) :
    ¬(test «rebbi-abun-b-bisna» a b ∧ test «rebbi-jonathan-from-bet-gubrin» b c) := by
  simp [test,«rebbi-abun-b-bisna»,«rebbi-jonathan-from-bet-gubrin»] at * <;> grind

end Talmud.PaternalHouseInference
