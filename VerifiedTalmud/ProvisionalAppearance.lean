import VerifiedTalmud.Catalog

namespace Talmud.ProvisionalAppearance
open Catalog

/- SOURCE: Keritot 24b:11–13.
MODELING: Model the two explanations of the provisional case separately. For the definite case use the timing distinction in the English explanation of Ashi. Count the appearance test as an explanation of the stated disposition rather than a declaration of actual sacred status. -/

def explains (p : Person) (provisional later : Prop) :=
  (p = «rabbah-b-nachmani» ∧ provisional) ∨
  (p = «rav-ashi» ∧ (provisional ∨ later))

theorem excess (x y : Prop) :
    (explains «rav-ashi» x y ∧ ¬explains «rabbah-b-nachmani» x y)
      ↔ ¬x ∧ y := by
  have ne : «rav-ashi» ≠ «rabbah-b-nachmani» := by decide
  unfold explains
  grind

theorem selective (x : Prop) :
    (explains «rav-ashi» x True ↔ explains «rav-ashi» x False) ↔ x := by
  have ne : «rav-ashi» ≠ «rabbah-b-nachmani» := by decide
  unfold explains
  grind

theorem typeInsufficient :
    ¬∃ f : Prop → Prop, ∀ x y, f (explains «rabbah-b-nachmani» x y) ↔
      explains «rav-ashi» x y := by
  rintro ⟨f,h⟩
  have a := h False False
  have b := h False True
  have ne : «rav-ashi» ≠ «rabbah-b-nachmani» := by decide
  simp [explains,ne,Ne.symm ne] at a b
  contradiction

end Talmud.ProvisionalAppearance
