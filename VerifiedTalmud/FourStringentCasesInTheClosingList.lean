import VerifiedTalmud.Catalog
/-! 134a:19. Count the two firstborn categories separately in the closing list of uncertainties. Keep the order of the listed cases and distinguish them from the offering and dough cases. -/
namespace Talmud.FourStringentCasesInTheClosingList
open Catalog

def words : List String := ["קרבן", "אשתו", "וחלה", "ובכור", "בהמה", "טמאה", "ובכור", "בהמה", "טהורה", "לחיוב"]

inductive CaseKind where | wifeOffering | dough | uncleanFirstborn | cleanFirstborn deriving DecidableEq
abbrev stringent := [CaseKind.wifeOffering,.dough,.uncleanFirstborn,.cleanFirstborn]
abbrev firstborn (c : CaseKind) := c = .uncleanFirstborn ∨ c = .cleanFirstborn

theorem textualCase  :
    ((words.drop 0).take 10 = ["קרבן", "אשתו", "וחלה", "ובכור", "בהמה", "טמאה", "ובכור", "בהמה", "טהורה", "לחיוב"]) ∧
    (stringent.length = 4 ∧ stringent.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : CaseKind) :
    ((words.drop 3).take 7 = ["ובכור", "בהמה", "טמאה", "ובכור", "בהמה", "טהורה", "לחיוב"]) ∧
    (c ∈ stringent.drop 2 ↔ firstborn c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.FourStringentCasesInTheClosingList
