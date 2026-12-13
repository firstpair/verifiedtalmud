import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 44a:9-10. Rabban Gamliel and the Rabbis give different limiting functions to the bread clause.
MODEL: Among praised produce let b be bread, r raw chewed wheat, g Gamliel’s reading. Exclude simultaneous bread and raw status. Track the full grace requirement only.
-/
namespace Talmud.BreadClauseReach
open Catalog

def test (v : Person) (b r g : Prop) := v=«rabban-gamliel» ∧ (¬(b ∧ r) ∧ (b ∨ g ∧ ¬r))

theorem criterion (b r : Prop) :
    test «rabban-gamliel» b r True ∧ ¬test «rabban-gamliel» b r False ↔ ¬b ∧ ¬r := by
  simp [test] at * <;> grind

theorem boundary (b r : Prop) (h : ¬(b ∧ r)) :
    (¬test «rabban-gamliel» b r True ∧ ¬test «rabban-gamliel» b r False) ↔ r := by
  simp [test] at * <;> grind

end Talmud.BreadClauseReach
