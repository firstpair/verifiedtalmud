import VerifiedTalmud.Catalog
/-! 5b:1. Represent the first interpretation of se’et by the elevation of the hills in the supporting verse. The second word is explained through attachment. Keep its supporting image distinct from the hills. -/
namespace Talmud.ElevationAndAttachmentInTwoGlosses
open Catalog

def words : List String := ["(ויקרא", "יד,", "נו)", "ולשאת", "ולספחת", "ואין", "שאת", "אלא", "לשון", "גבוה", "שנא'", "(ישעיהו", "ב,", "יד)", "ועל", "[כל]", "ההרים", "הרמים", "ועל", "[כל]", "הגבעות", "הנשאות", "ואין", "ספחת", "אלא", "טפילה", "שנאמר", "(שמואל", "א", "ב,", "לו)", "ספחני", "נא", "אל", "אחת", "הכהונות", "לאכל", "פת", "לחם"]

inductive Sense where | elevation | attachment deriving DecidableEq
abbrev gloss (second : Bool) := if second then Sense.attachment else Sense.elevation

theorem textualCase  :
    ((words.drop 5).take 5 = ["ואין", "שאת", "אלא", "לשון", "גבוה"] ∧
     (words.drop 20).take 2 = ["הגבעות", "הנשאות"]) ∧
    (gloss false = .elevation) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 22).take 4 = ["ואין", "ספחת", "אלא", "טפילה"] ∧
     (words.drop 31).take 5 = ["ספחני", "נא", "אל", "אחת", "הכהונות"]) ∧
    (gloss s = .attachment ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ElevationAndAttachmentInTwoGlosses
