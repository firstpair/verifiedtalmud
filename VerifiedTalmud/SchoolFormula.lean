import VerifiedTalmud.Catalog

namespace Talmud.SchoolFormula
open Catalog

/- SOURCE: Sanhedrin 17b:6–7.
MODELING: Both objections assume a citation in another’s name excludes assigning the formula to the cited speaker himself. Mark Hamnuna by none because his generation is unspecified. In the second objection the two named glosses may be exchanged as a pair. -/

def fits (speaker : Person) (source : Option Person) :=
  (source = some «rav-huna» ∨ source = none) ∧ source ≠ some speaker
def assignment (sent laughed : Person) :=
  (sent=«rabbi-yose-b-chanina» ∧ laughed=«rabbi-elazar-b-pedat») ∨
  (sent=«rabbi-elazar-b-pedat» ∧ laughed=«rabbi-yose-b-chanina»)

theorem unique (s : Option Person) :
    fits «rav-huna» s ↔ s=none := by
  unfold fits
  grind

theorem evidence (p : Person) :
    (∀ s, fits p s → s=none) ↔ p = «rav-huna» := by
  constructor
  · intro h
    have a := h (some «rav-huna»)
    unfold fits at *
    grind
  · intro h
    subst p
    exact fun s => (unique s).mp

theorem inversion (s l : Person) :
    (assignment s l ∧ s ≠ «rabbi-yose-b-chanina») ↔
    s=«rabbi-elazar-b-pedat» ∧ l=«rabbi-yose-b-chanina» := by
  have ne : «rabbi-elazar-b-pedat» ≠ «rabbi-yose-b-chanina» := by decide
  unfold assignment
  grind

theorem missingConstraint :
    ¬∀ s l : Person, s≠«rabbi-yose-b-chanina» → l=«rabbi-yose-b-chanina» := by
  intro h
  have ne : «rabbi-elazar-b-pedat» ≠ «rabbi-yose-b-chanina» := by decide
  exact ne (h _ _ ne)

end Talmud.SchoolFormula
