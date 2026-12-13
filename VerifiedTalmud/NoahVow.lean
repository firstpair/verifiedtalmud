import VerifiedTalmud.Catalog
/-! 31a:6. Semantic contrast between the consecutive vow formulas in paragraphs 5–7. The domain consists of the two groups there. -/
namespace Talmud.NoahVow
open Catalog

def restricted (ancestor : Person) (israel : Prop) :=
  (ancestor = «noah» ∧ ¬ israel) ∨ (ancestor = «abraham» ∧ israel)

theorem complement (i : Prop) : restricted «abraham» i ↔ ¬ restricted «noah» i := by
  have n : «abraham» ≠ «noah» := by decide
  simp [restricted,n,Ne.symm n]

theorem invert (a : Person) (h : a = «noah» ∨ a = «abraham») (i j : Prop) :
    (restricted a i ↔ restricted a j) ↔ (i ↔ j) := by
  have n : «abraham» ≠ «noah» := by decide
  unfold restricted
  grind

end Talmud.NoahVow
