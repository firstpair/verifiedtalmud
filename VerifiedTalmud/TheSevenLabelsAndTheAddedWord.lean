import VerifiedTalmud.Catalog
/-! 22b:2–4. Count the singular label in the list itself, excluding the plural introduction and the subsequent explanations. The gloss adds further, suggesting a claim to have met every obligation already. Check both readings against the transmitted words. -/
namespace Talmud.TheSevenLabelsAndTheAddedWord
open Catalog

def paragraph2 : List String := ["ומכות", "פרושין", "וכו'", "ת\"ר", "שבעה", "פרושין", "הן", "פרוש", "שיכמי", "פרוש", "נקפי", "פרוש", "קיזאי", "פרוש", "מדוכיא", "פרוש", "מה", "חובתי", "ואעשנה", "פרוש", "מאהבה", "פרוש", "מיראה"]
def paragraph3 : List String := ["פרוש", "שיכמי", "זה", "העושה", "מעשה", "שכם", "פרוש", "נקפי", "זה", "המנקיף", "את", "רגליו", "פרוש", "קיזאי", "א\"ר", "נחמן", "בר", "יצחק", "זה", "המקיז", "דם", "לכתלים", "פרוש", "מדוכיא", "אמר", "רבה", "בר", "שילא", "דמשפע", "כי", "מדוכיא"]
def paragraph4 : List String := ["פרוש", "מה", "חובתי", "ואעשנה", "הא", "מעליותא", "היא", "אלא", "דאמר", "מה", "חובתי", "תו", "ואעשנה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev labels := paragraph2.filter (fun w => w == "פרוש")
abbrev gloss (further : Bool) := ["מה","חובתי"] ++ (if further then ["תו"] else []) ++ ["ואעשנה"]

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 37).take 4 = ["א\"ר", "נחמן", "בר", "יצחק"]) else
  if p = «rabba-bar-sheila» then decide ((words.drop 48).take 3 = ["רבה", "בר", "שילא"]) else
  false

theorem textualCase  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabba-bar-sheila» = true ∧
     (words.drop 4).take 3 = ["שבעה", "פרושין", "הן"] ∧
     (words.drop 19).take 4 = ["פרוש", "מאהבה", "פרוש", "מיראה"]) ∧
    (labels.length = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabba-bar-sheila» = true ∧
     (words.drop 54).take 7 = ["פרוש", "מה", "חובתי", "ואעשנה", "הא", "מעליותא", "היא"] ∧
     (words.drop 61).take 6 = ["אלא", "דאמר", "מה", "חובתי", "תו", "ואעשנה"]) ∧
    ((paragraph4.drop 1).take 3 = gloss false ∧ (paragraph4.drop 9) = gloss true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheSevenLabelsAndTheAddedWord
