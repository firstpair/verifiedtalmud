import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 5:2:11. Rabbi Yishmael derives the third degree for teruma and then the fourth for sacred food by successive comparisons.
MODEL: Record the two comparisons as conditional inferential steps. Distinguish whichever conclusions are forced by them from conclusions true on independent grounds.
-/
namespace Talmud.SuccessivePurityInferences
open Catalog

def test (v : Person) (second stepOne stepTwo third fourth : Prop) := v=«rabbi-yishmael-b-elisha» ∧ (second ∧ stepOne → third) ∧ (third ∧ stepTwo → fourth)

theorem criterion (s a b : Prop) :
    (∀ x y : Prop, test «rabbi-yishmael-b-elisha» s a b x y → y) ↔ s ∧ a ∧ b := by
  constructor
  · intro h
    have q := h (s ∧ a) (s ∧ a ∧ b)
    simp [test] at q <;> grind
  · intro h x y k
    simp [test] at k <;> grind

theorem boundary (a b x y : Prop) (h : test «rabbi-yishmael-b-elisha» True a b x y) (q : ¬y) :
    (a → x ∧ ¬b) ∧ (b → ¬x ∧ ¬a) := by
  simp [test] at * <;> grind

end Talmud.SuccessivePurityInferences
