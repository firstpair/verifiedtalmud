import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 9:5:6-7. Abraham and Job exemplify love and fear following two different arguments against contrary conduct.
MODEL: Compare the restraints implied by the two exemplary motives. Test logical sufficiency, without attributing contrary behavior to either person.
-/
namespace Talmud.LoveFearExemplars
open Catalog

def test (v : Person) (h r : Prop) := v=«abraham» ∧ ¬h ∨ v=«job-of-uz» ∧ ¬r

theorem criterion (h r : Prop) :
    ¬(test «abraham» h r ↔ test «job-of-uz» h r) ↔ (h ↔ ¬r) := by
  simp [test,«abraham»,«job-of-uz»] at * <;> grind

theorem boundary (h r : Prop) :
    test «abraham» h r ∧ test «job-of-uz» h r ↔ ¬(h ∨ r) := by
  simp [test,«abraham»,«job-of-uz»] at * <;> grind

end Talmud.LoveFearExemplars
