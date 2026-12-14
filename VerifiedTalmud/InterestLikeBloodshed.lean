import VerifiedTalmud.Catalog
/-! 61b:18. The flags mark the two kinds of offender compared from the verse in Ezekiel. Only a case that is neither bloodshed nor lending at interest remains open to restitution. The passage goes on to discuss this reading. -/
namespace Talmud.InterestLikeBloodshed
open Catalog

def words : List String := ["רבא", "אמר", "מגופיה", "דקרא", "שמיע", "ליה", "(יחזקאל", "יח,", "יג)", "מות", "יומת", "דמיו", "בו", "יהיה", "הוקשו", "מלוי", "רבית", "לשופכי", "דמים", "מה", "שופכי", "דמים", "לא", "ניתנו", "להשבון", "אף", "מלוי", "רבית", "לא", "ניתנו", "להשבון"]

abbrev returnable (bloodshed interest : Bool) := !(bloodshed || interest)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 14).take 5 = ["הוקשו", "מלוי", "רבית", "לשופכי", "דמים"]) ∧
    (returnable true false = returnable false true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 19).take 12 = ["מה", "שופכי", "דמים", "לא", "ניתנו", "להשבון", "אף", "מלוי", "רבית", "לא", "ניתנו", "להשבון"]) ∧
    (returnable a b = true ↔ a = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.InterestLikeBloodshed
