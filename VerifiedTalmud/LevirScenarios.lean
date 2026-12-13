import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 13:1:6. Yudan father of Mattaniah and Eudaimon give alternatives to the challenge in 13:1:5.
MODEL: distinguish sufficient scenarios. Eudaimon's living case is isolated to test what it adds.
-/
namespace Talmud.LevirScenarios
open Catalog

def scenario (v : Person) (alive repudiated fatherOnly : Prop) :=
  (v = «rebbi-yudan-the-father-of-rebbi-mattaniah1» ∧ ¬alive ∧ ¬repudiated) ∨
  (v = «rebbi-eudaimon» ∧ alive ∧ fatherOnly)

theorem sufficientAcrossCases (r f : Prop) :
    (∀ a, scenario «rebbi-yudan-the-father-of-rebbi-mattaniah1» a r f ∨
      scenario «rebbi-eudaimon» a r f) ↔ ¬r ∧ f := by
  simp [scenario,«rebbi-eudaimon»,«rebbi-yudan-the-father-of-rebbi-mattaniah1»]
  constructor
  · intro h
    have x := h False
    have y := h True
    grind
  · grind

theorem diagnose (a r f : Prop) :
    ¬ (scenario «rebbi-yudan-the-father-of-rebbi-mattaniah1» a r f ∨
       scenario «rebbi-eudaimon» a r f) ↔
       (a ∧ ¬ f) ∨ (¬ a ∧ r) := by
  simp [scenario,«rebbi-eudaimon»,«rebbi-yudan-the-father-of-rebbi-mattaniah1»]
  grind

end Talmud.LevirScenarios
