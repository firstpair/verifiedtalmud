import VerifiedTalmud.Catalog
/-! 6b:13–14. Meat, not milk: the milk of a disqualified consecrated animal stays forbidden. The first flag marks a consecrated animal, the second benefit rather than eating. Perhaps non-sacred milk is forbidden to eat but permitted for benefit, while consecrated milk is forbidden even for benefit. -/
namespace Talmud.MeatNotMilkOfDisqualifiedOfferings
open Catalog

def paragraph13 : List String := ["אלא", "מדגלי", "רחמנא", "דבפסולי", "המוקדשין", "(דברים", "יב", "טו)", "תזבח", "ולא", "גיזה", "בשר", "ולא", "חלב", "הא", "דחולין", "שרי"]
def paragraph14 : List String := ["ואימא", "דחולין", "אסור", "באכילה", "ושרי", "בהנאה", "דקדשים", "בהנאה", "נמי", "אסור"]

def words : List String := paragraph13 ++ paragraph14
abbrev milkUse (consecrated benefit : Bool) : Bool := !consecrated && benefit

theorem textualCase (b : Bool) :
    ((words.drop 11).take 3 = ["בשר", "ולא", "חלב"]) ∧
    (milkUse true b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    ((words.drop 17).take 6 = ["ואימא", "דחולין", "אסור", "באכילה", "ושרי", "בהנאה"]) ∧
    (milkUse false true = true ∧ milkUse false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MeatNotMilkOfDisqualifiedOfferings
