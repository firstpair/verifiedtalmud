import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 35a:10-11. The Jerusalem second-tithe etrog distinguishes lack of personal ownership under Rabbi Meir from lack of permission to eat.
MODEL: Assume consumption permitted in Jerusalem. Compare the two proposed defects, without assigning the individual amora beyond the suggested inference.
-/
namespace Talmud.TitheEtrogOwnership
open Catalog

def test (v : Person) (b o e : Prop) := v=«rabbi-meir» ∧ ((b ∧ ¬o ∨ ¬b ∧ ¬e))

theorem criterion (o e : Prop) :
    test «rabbi-meir» True o e ∧ ¬test «rabbi-meir» False o e ↔ ¬o ∧ e := by
  simp [test] at * <;> grind

theorem boundary (o e : Prop) :
    (test «rabbi-meir» True o e ↔ test «rabbi-meir» False o e) ↔ (o ↔ e) := by
  simp [test] at * <;> grind

end Talmud.TitheEtrogOwnership
