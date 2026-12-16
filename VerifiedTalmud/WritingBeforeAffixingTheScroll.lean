import VerifiedTalmud.Catalog
/-! 34a:15. Writing first and then affixing can be done on stone. The two media in this comparison are stone and scroll. The analogy imposes a scroll requirement in addition to the sequence. -/
namespace Talmud.WritingBeforeAffixingTheScroll
open Catalog

def words : List String := ["ומאחר", "דכתיב", "[וכתבתם]", "האי", "גזירה", "שוה", "למה", "לי", "אי", "לאו", "גזירה", "שוה", "הוה", "אמינא", "ליכתבא", "אאבנא", "וליקבעה", "אסיפא", "קמ\"ל:"]

abbrev affix711 (first scroll analogy : Bool) := first && (!analogy || scroll)

theorem textualCase (f : Bool) :
    ((words.drop 8).take 10 = ["אי", "לאו", "גזירה", "שוה", "הוה", "אמינא", "ליכתבא", "אאבנא", "וליקבעה", "אסיפא"]) ∧
    (affix711 f false false = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f s : Bool) :
    ((words.drop 18).take 1 = ["קמ\"ל:"]) ∧
    (affix711 f s false ≠ affix711 f s true ↔ f = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

end Talmud.WritingBeforeAffixingTheScroll
