import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 2:6:1-6. The childbirth reading of the three obligations leads to a timing principle echoed by Ayvu bar Naggari and Bisna from different verses.
MODEL: Restrict the claim about accusation to times of danger as a necessary condition. No implication from danger to accusation or causal claim about childbirth.
-/
namespace Talmud.ThreeObligationsCoverage
open Catalog

def test (v : Person) (accusation danger : Nat → Prop) := (v=«rebbi-ayvu-b-naggari» ∨ v=«rebbi-bisna») ∧ ∀ t, accusation t → danger t

theorem criterion (a b d : Nat → Prop) :
    test «rebbi-ayvu-b-naggari» a d ∧ test «rebbi-bisna» b d ↔ test «rebbi-ayvu-b-naggari» (fun t => a t ∨ b t) d := by
  simp [test,«rebbi-ayvu-b-naggari»,«rebbi-bisna»] at * <;> grind

theorem boundary (a b d : Nat → Prop) (_h : test «rebbi-ayvu-b-naggari» a d) (_k : test «rebbi-bisna» a b) :
    test «rebbi-bisna» a (fun t => d t ∧ b t) := by
  simp [test,«rebbi-ayvu-b-naggari»,«rebbi-bisna»] at * <;> grind

end Talmud.ThreeObligationsCoverage
