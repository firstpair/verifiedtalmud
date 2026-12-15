import VerifiedTalmud.Catalog
/-! 8a:11. The first flag marks impurity of the person’s own body, the second Abaye’s verse. Without the verse, bodily impurity could be examined by lamplight. With his verse, even bodily impurity is examined only by daylight. -/
namespace Talmud.BodilyImpurityByDaylight
open Catalog

def words : List String := ["ואביי", "אי", "מהתם", "הוה", "אמינא", "הני", "מילי", "טומאה", "דלאו", "דגופיה", "אבל", "טומאה", "דגופיה", "אפילו", "לאורו", "נמי", "קא", "משמע", "לן:"]

abbrev lampOk (ofBody abayeVerse : Bool) : Bool := ofBody && !abayeVerse

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 1 = ["ואביי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 10).take 6 = ["אבל", "טומאה", "דגופיה", "אפילו", "לאורו", "נמי"]) ∧
    (lampOk b false = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 3).take 7 = ["הוה", "אמינא", "הני", "מילי", "טומאה", "דלאו", "דגופיה"]) ∧
    (lampOk true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BodilyImpurityByDaylight
