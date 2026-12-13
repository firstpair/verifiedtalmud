import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maaser Sheni 5:3:5. Joshua ben Levi cites twenty-four references calling priests Levites against exclusion by terminology.
MODEL: Compare the count of relevant readings with a hypothetical filter removing disputed examples. Only test whether any lexical counterexample survives.
-/
namespace Talmud.PriestLeviCountercase
open Catalog

def test (v : Person) (discarded surviving : Nat) := v=«rabbi-yehoshua-b-levi» ∧ discarded+surviving=24

theorem criterion (d s : Nat) (h : test «rabbi-yehoshua-b-levi» d s) :
    s≥1 ↔ d≤23 := by
  simp [test] at * <;> grind

theorem boundary (d s : Nat) (h : test «rabbi-yehoshua-b-levi» d s) :
    s>d ↔ d<12 := by
  simp [test] at * <;> grind

end Talmud.PriestLeviCountercase
