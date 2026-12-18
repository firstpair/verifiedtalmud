import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 29a:8-9. The case of Shmuel HaKatan is reconciled with the concern for reversal ascribed to Rava.
MODEL: Hold confusion during the disputed blessing fixed. Compare suspicion alone with the restriction that removal requires failure to begin. Do not choose between alternate transmitters of the restriction.
-/
namespace Talmud.StartedBlessingRemoval
open Catalog

def test (v w : Person) (r c b : Prop) := v=«rava» ∧ w=«shmuel-the-little» ∧ (c ∧ (r → ¬b))

def attribution9 : List String := ["שאני", "שמואל", "הקטן", "דאתחיל", "בה", "דאמר", "רב", "יהודה", "אמר", "רב", "ואיתימא", "רבי", "יהושע", "בן", "לוי", "לא", "שנו", "אלא", "שלא", "התחיל", "בה", "אבל", "התחיל", "בה", "גומרה:"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution9.drop 6).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((attribution9.drop 8).take 3 = ["אמר", "רב", "ואיתימא"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution9.drop 11).take 4 = ["רבי", "יהושע", "בן", "לוי"]) else
  false

theorem criterion (c b : Prop) :
    (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «rabbi-yehoshua-b-levi» = true) ∧
    (test «rava» «shmuel-the-little» False c b ∧ ¬test «rava» «shmuel-the-little» True c b ↔ c ∧ b) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rava»,«shmuel-the-little»] at * <;> grind

theorem boundary (r c : Prop) :
    (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «rabbi-yehoshua-b-levi» = true) ∧
    ((test «rava» «shmuel-the-little» r c False ↔ test «rava» «shmuel-the-little» r c True) ↔ ¬c ∨ ¬r) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rava»,«shmuel-the-little»] at * <;> grind

end Talmud.StartedBlessingRemoval
