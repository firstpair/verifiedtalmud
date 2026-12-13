import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 13:5:1. Rabban Shimon ben Gamliel tests enclosures by whether further capture is needed.
MODEL: Restrict to the animal and enclosures in dispute. Compare the functional test against a categorical assessment by enclosure class. Require no further pursuit or restraint for completeness.
-/
namespace Talmud.EnclosureCompletion
open Catalog

def test (v : Person) (p r : Prop) := v=«rabban-shimon-b-gamliel-(ii)» ∧ (¬(p ∨ r))

theorem criterion (p r : Prop) :
    (¬test «rabban-shimon-b-gamliel-(ii)» p r ∧ test «rabban-shimon-b-gamliel-(ii)» False r) ↔ p ∧ ¬r := by
  simp [test] at * <;> grind

theorem boundary (p r c : Prop) (h : test «rabban-shimon-b-gamliel-(ii)» p r) :
    ¬((test «rabban-shimon-b-gamliel-(ii)» p r ↔ c) ∧ (test «rabban-shimon-b-gamliel-(ii)» True r ↔ c)) := by
  simp [test] at * <;> grind

end Talmud.EnclosureCompletion
