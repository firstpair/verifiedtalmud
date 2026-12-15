import VerifiedTalmud.Catalog
/-! 40a:1. Whether Rabbi Akiva retracted in favor of Rabbi Yehoshua. The first flag says he retracted, the second that the view adopted is Rabbi Yehoshua’s. Rav Yosef is named only in the English, so he is not listed. A rule known by inference might hold for a mishna and not for a baraita; one heard explicitly holds for both. The first flag says it was heard explicitly, the second that the case is in a mishna. -/
namespace Talmud.RabbiAkivaHeardItExplicitly
open Catalog

def words : List String := [".", "הדר", "ביה", "ר\"ע", "לגביה", "דרבי", "יהושע.", "ואי", "מכללא", "מאי", "דילמא", "ה\"מ", "במתניתין", "אבל", "בברייתא", "לא", "א\"ל", "אנא", "בפירוש", "שמיע", "לי"]

abbrev followsYehoshua (akivaRetracted ruleIsYehoshuas : Bool) : Bool := akivaRetracted && ruleIsYehoshuas
abbrev covers (heardExplicitly inMishna : Bool) : Bool := heardExplicitly || inMishna

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 1).take 3 = ["הדר", "ביה", "ר\"ע"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 4).take 3 = ["לגביה", "דרבי", "יהושע."]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 1).take 6 = ["הדר", "ביה", "ר\"ע", "לגביה", "דרבי", "יהושע."]) ∧
    (followsYehoshua true true = true ∧ followsYehoshua false y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 17).take 4 = ["אנא", "בפירוש", "שמיע", "לי"]) ∧
    (covers true m = true ∧ covers false true = true ∧ covers false false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RabbiAkivaHeardItExplicitly
