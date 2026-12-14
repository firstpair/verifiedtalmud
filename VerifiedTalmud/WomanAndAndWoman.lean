import VerifiedTalmud.Catalog
/-! 83b:12. The first flag marks the word with the extra vav (ואשה), the second the case of intercourse in an unnatural manner. The male prohibition comes from “a woman” without the vav. The flags are as before; the unnatural case comes from the extra vav of “and a woman”. -/
namespace Talmud.WomanAndAndWoman
open Catalog

def words : List String := ["ורבנן", "זכר", "גרידא", "מנא", "להו", "מאשה", "באשה", "שלא", "כדרכה", "מנא", "להו", "מואשה"]

abbrev derivedFrom (extraVav unnatural : Bool) := unnatural == extraVav

theorem textualCase (v : Bool) :
    ((words.drop 1).take 5 = ["זכר", "גרידא", "מנא", "להו", "מאשה"]) ∧
    (derivedFrom v false = !v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    ((words.drop 6).take 6 = ["באשה", "שלא", "כדרכה", "מנא", "להו", "מואשה"]) ∧
    (derivedFrom v true = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.WomanAndAndWoman
