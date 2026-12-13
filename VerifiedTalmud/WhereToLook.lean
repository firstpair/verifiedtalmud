import VerifiedTalmud.Catalog
/-! 11a:5–6. Model the contrast in Rav Pappa’s correction by two qualitative features, abundance of Scripture and abundance of transmitted rulings. Apply the next paragraph’s study advice to these two topics alone. -/
namespace Talmud.WhereToLook
open Catalog

inductive Topic where | lesions | tents deriving DecidableEq
open Topic
def profile (who : Person) (t : Topic) (text rulings : Prop) :=
  who = «rav-pappa» ∧ ((t = lesions ∧ text ∧ ¬ rulings) ∨ (t = tents ∧ ¬ text ∧ rulings))

theorem exclusive (t : Topic) (a b : Prop) (h : profile «rav-pappa» t a b) :
    (a ↔ ¬ b) ∧ (b ↔ ¬ a) := by
  unfold profile at h
  grind

theorem whereToLook (t : Topic) (a b : Prop) (h : profile «rav-pappa» t a b) :
    (t = lesions ↔ a) ∧ (t = tents ↔ b) := by
  unfold profile at h
  grind

theorem separate (x y : Topic) (a b : Prop)
    (h : profile «rav-pappa» x a b) (k : profile «rav-pappa» y a b) : x = y := by
  unfold profile at *
  grind

end Talmud.WhereToLook
