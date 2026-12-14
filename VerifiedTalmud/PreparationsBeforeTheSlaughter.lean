import VerifiedTalmud.Catalog
/-! 69a:2–3. The first flag marks preparations done after the slaughter, the second Rabbi Eliezer’s view. Since preparations after the slaughter override Shabbat, he infers that those before it do too. Preparations after the slaughter override Shabbat only because the slaughter has already overridden it; before the slaughter that reason is absent. -/
namespace Talmud.PreparationsBeforeTheSlaughter
open Catalog

def paragraph2 : List String := ["תניא", "אמר", "רבי", "אליעזר", "ומה", "לי", "אם", "דחו", "מכשירי", "מצוה", "שלאחר", "שחיטה", "את", "השבת", "דאיתעביד", "ליה", "מצוה", "לא", "ידחו", "מכשירי", "מצוה", "שלפני", "שחיטה", "את", "השבת"]
def paragraph3 : List String := ["אמר", "לו", "ר'", "עקיבא", "דמה", "לי", "אם", "דחו", "מכשירי", "מצוה", "שלאחר", "שחיטה", "את", "השבת", "שהרי", "דחתה", "שחיטה", "את", "השבת", "תאמר", "ידחו", "מכשירי", "מצוה", "שלפני", "שחיטה", "את", "השבת", "שלא", "דחתה", "שחיטה", "את", "השבת", "דבר", "אחר", "שמא", "ימצא", "זבח", "פסול", "ונמצא", "מחלל", "את", "השבת", "למפרע"]

def words : List String := paragraph2 ++ paragraph3
abbrev overridesShabbat (afterSlaughter eliezerView : Bool) := afterSlaughter || eliezerView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 0).take 4 = ["תניא", "אמר", "רבי", "אליעזר"]) else
  if p = «rabbi-akiva» then decide ((words.drop 25).take 4 = ["אמר", "לו", "ר'", "עקיבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 17).take 8 = ["לא", "ידחו", "מכשירי", "מצוה", "שלפני", "שחיטה", "את", "השבת"]) ∧
    (overridesShabbat false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 39).take 5 = ["שהרי", "דחתה", "שחיטה", "את", "השבת"]) ∧
    (overridesShabbat true false = true ∧ overridesShabbat false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PreparationsBeforeTheSlaughter
