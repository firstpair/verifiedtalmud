import VerifiedTalmud.Catalog
/-! 33a:16–17. The question assumes the fourth blessing; the flags mark Rav Yosef’s view and placement there. Plain Rav Yosef is Rav Yosef bar Ḥiyya. Rav Yosef: since it is wisdom, it was set in the blessing of wisdom; the Rabbis: since it concerns the weekday, in a weekday blessing. -/
namespace Talmud.HavdalaInGracesKnowledge
open Catalog

def paragraph16 : List String := ["הבדלה", "בחונן", "הדעת", "מ\"ט"]
def paragraph17 : List String := ["א\"ר", "יוסף", "מתוך", "שהיא", "חכמה", "קבעוה", "בברכת", "חכמה", "ורבנן", "אמרי", "מתוך", "שהיא", "חול", "לפיכך", "קבעוה", "בברכת", "חול"]

def words : List String := paragraph16 ++ paragraph17
abbrev reason (yosefView inFourth : Bool) : String := if !inFourth then "none" else if yosefView then "wisdom" else "weekday"

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 5).take 1 = ["יוסף"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 4 = ["הבדלה", "בחונן", "הדעת", "מ\"ט"]) ∧
    (reason y true ≠ "none") := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 6).take 6 = ["מתוך", "שהיא", "חכמה", "קבעוה", "בברכת", "חכמה"]) ∧
    (reason true true = "wisdom" ∧ reason false true = "weekday") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HavdalaInGracesKnowledge
