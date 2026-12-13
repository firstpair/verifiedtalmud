import VerifiedTalmud.Catalog

namespace Talmud.CleanBody
open Catalog
set_option autoImplicit false

/- Compare the two proposed tests on independent logical inputs. -/
def fails (reader exemplar : Person) (wind sleep : Prop) :=
  exemplar = «elisha-the-master-of-the-wings» ∧
  ((reader = «abaye» ∧ wind) ∨ (reader = «rava» ∧ sleep))

theorem overlap (w s : Prop) :
    (¬fails «abaye» «elisha-the-master-of-the-wings» w s ∧
     ¬fails «rava» «elisha-the-master-of-the-wings» w s) ↔ ¬(w ∨ s) := by
  have h : «abaye» ≠ «rava» := by decide
  unfold fails
  grind

theorem equivalence_on_domain (allowed : Prop → Prop → Prop) :
    (∀ w s, allowed w s → (fails «abaye» «elisha-the-master-of-the-wings» w s ↔
      fails «rava» «elisha-the-master-of-the-wings» w s)) ↔
    (∀ w s, allowed w s → (w ↔ s)) := by
  have h : «abaye» ≠ «rava» := by decide
  simp [fails,h,Ne.symm h]

theorem independent :
    fails «abaye» «elisha-the-master-of-the-wings» True False ∧
    ¬fails «rava» «elisha-the-master-of-the-wings» True False ∧
    fails «rava» «elisha-the-master-of-the-wings» False True ∧
    ¬fails «abaye» «elisha-the-master-of-the-wings» False True := by
  have h : «abaye» ≠ «rava» := by decide
  simp [fails,h,Ne.symm h]

end Talmud.CleanBody
