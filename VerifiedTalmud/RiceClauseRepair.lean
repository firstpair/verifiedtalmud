import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 37b:1-3. The objection contrasts Rabban Gamliel’s three blessings with the shortened conclusion for broken bread and proposes correcting the rice clause.
MODEL: Encode only three blessings, one abridged or neither as counts. Model the discussion’s inference from pounded wheat to broken bread. Flag g selects Rabban Gamliel against the Rabbis.
-/
namespace Talmud.RiceClauseRepair
open Catalog

def test (v : Person) (g : Prop) (b r : Nat) := v=«rabban-gamliel» ∧ ((g ∧ b=3 ∧ r=1) ∨ (¬g ∧ b=1 ∧ r=0))

theorem criterion (g : Prop) (r : Nat) :
    test «rabban-gamliel» g 1 r ↔ ¬g ∧ r=0 := by
  simp [test] at * <;> grind

theorem boundary (g : Prop) (b : Nat) :
    test «rabban-gamliel» g b 1 ↔ g ∧ b=3 := by
  simp [test] at * <;> grind

end Talmud.RiceClauseRepair
