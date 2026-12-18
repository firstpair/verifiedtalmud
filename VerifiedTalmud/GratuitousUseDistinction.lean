import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 32b:10-12. Rabbi Eliezer’s inclusion of negligible benefits explains the wider vow.
MODEL: Classify uses as food preparation, ordinary nonfood use or a normally overlooked favor such as passage. For the wider vow include all three.
-/
namespace Talmud.GratuitousUseDistinction
open Catalog

def test (v : Person) (f n g : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ (f ∨ n ∨ g)

def attribution12 : List String := ["גמ׳", "מאן", "תנא", "אמר", "רב", "אדא", "בר", "אהבה", "רבי", "אליעזר", "היא", "דתניא", "רבי", "אליעזר", "אומר", "אפילו", "ויתור", "אסור", "במודר", "הנאה"]

def participant (p : Person) : Bool :=
  if p = «rav-adda-bar-ahava-unspecified» then decide ((attribution12.drop 4).take 4 = ["רב", "אדא", "בר", "אהבה"]) else
  false

theorem criterion (f n g : Prop) :
    (participant «rav-adda-bar-ahava-unspecified» = true) ∧
    (test «rabbi-eliezer-b-hyrcanus» f n g ∧ ¬f ↔ ¬f ∧ (n ∨ g)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (f n g : Prop) :
    (participant «rav-adda-bar-ahava-unspecified» = true) ∧
    (test «rabbi-eliezer-b-hyrcanus» f n g ∧ ¬test «rabbi-eliezer-b-hyrcanus» f n False ↔ g ∧ ¬f ∧ ¬n) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.GratuitousUseDistinction
