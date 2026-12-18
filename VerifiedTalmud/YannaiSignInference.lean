import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 62b:6. Rabbi Yannai infers a death from a missing sign and confidence in the expected return. Study had detained the traveler.
MODEL: Test the inference with a possible delay and with an independent assumption that every arrival produces a visible sign.
-/
namespace Talmud.YannaiSignInference
open Catalog

def test (v : Person) (alive delayed arrives sign : Prop) := v=«rabbi-yannai» ∧ (alive ∧ ¬delayed → arrives) ∧ (arrives → sign) ∧ ¬sign

def attribution6 : List String := ["יהודה", "בריה", "דר'", "חייא", "חתניה", "דר'", "ינאי", "הוה", "אזיל", "ויתיב", "בבי", "רב", "וכל", "בי", "שמשי", "הוה", "אתי", "לביתיה", "וכי", "הוה", "אתי", "הוה", "קא", "חזי", "קמיה", "עמודא", "דנורא", "יומא", "חד", "משכתיה", "שמעתא", "כיון", "דלא", "חזי", "ההוא", "סימנא", "אמר", "להו", "רבי", "ינאי", "כפו", "מטתו", "שאילמלי", "יהודה", "קיים", "לא", "ביטל", "עונתו", "הואי", "(קהלת", "י,", "ה)", "כשגגה", "שיוצא", "מלפני", "השליט", "ונח", "נפשיה"]

def participant (p : Person) : Bool :=
  if p = «yehudah-b-hiyya» then decide ((attribution6.drop 0).take 4 = ["יהודה", "בריה", "דר'", "חייא"]) else
  if p = «rabbi-chiyya» then decide ((attribution6.drop 2).take 2 = ["דר'", "חייא"]) else
  false

theorem criterion (l d a s : Prop) :
    (participant «yehudah-b-hiyya» = true ∧
     participant «rabbi-chiyya» = true) ∧
    (test «rabbi-yannai» l d a s ↔ ¬s ∧ ¬a ∧ (l → d)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (d : Prop) :
    (participant «yehudah-b-hiyya» = true ∧
     participant «rabbi-chiyya» = true) ∧
    ((∀ l a s : Prop, test «rabbi-yannai» l d a s → ¬l) ↔ ¬d) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h k
    exact h True False False (by simp [test,k]) trivial
  · intro h l a s k
    simp [test] at k <;> grind

end Talmud.YannaiSignInference
