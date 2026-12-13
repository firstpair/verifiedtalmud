import VerifiedTalmud.Catalog

namespace Talmud.ReciprocalDistance
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 2:9:1–2.
MODELING: Track two ordered pairs of duties. Jacob ben Dosai initially infers reciprocity from the two unnamed teachings about leeks and onions. The separately named permissions limit these directions and the mustard case. No universal rule of torts is assumed. -/

inductive Pair where | leek | onion | mustard
open Pair
def third : Pair → Bool | mustard => true | _ => false
def exception (p : Person) (x : Pair) :=
  (p = «rabbi-elazar-b-shimon» ∧ x = onion) ∨ (p = «rabbi-yose-b-chalafta» ∧ x = mustard)

theorem independent (x : Pair) :
    ¬(exception «rabbi-elazar-b-shimon» x ∧ exception «rabbi-yose-b-chalafta» x) := by
  have h : «rabbi-elazar-b-shimon» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold exception
  grind

theorem common (x : Pair) :
    (¬exception «rabbi-elazar-b-shimon» x ∧ ¬exception «rabbi-yose-b-chalafta» x)
      ↔ x = leek := by
  have h : «rabbi-elazar-b-shimon» ≠ «rabbi-yose-b-chalafta» := by decide
  cases x <;> simp [exception,h,Ne.symm h]

theorem direction :
    ¬ ∃ undirected : Bool → Prop, ∀ x : Pair,
      undirected (third x) ↔
        exception «rabbi-elazar-b-shimon» x := by
  rintro ⟨f,h⟩
  have e := (h onion).symm.trans (h leek)
  simp [exception] at e

end Talmud.ReciprocalDistance
