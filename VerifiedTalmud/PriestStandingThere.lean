import VerifiedTalmud.Catalog
/-! 57a:3–5. Say we buried. Priest there. -/
namespace Talmud.PriestStandingThere
open Catalog

def paragraph3 : List String := ["נאמנים", "לומר", "קברנו", "והא", "לית", "להו", "(ויקרא", "יט,", "יד)", "ולפני", "עור", "לא", "תתן", "מכשול", "א\"ר", "אבהו", "בכהן", "עומד", "שם"]
def paragraph4 : List String := ["ודילמא", "כהן", "טמא", "הוא", "דנקיט", "תרומה", "בידיה", "ודילמא", "תרומה", "טמאה", "היא", "דקאכיל", "מינה"]
def paragraph5 : List String := ["אי", "הכי", "מאי", "למימרא", "מהו", "דתימא", "לא", "בקיאי", "ביצירה", "קמ\"ל"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev trusted4997 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 14).take 2 = ["א\"ר", "אבהו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 0).take 3 = ["נאמנים", "לומר", "קברנו"]) ∧
    (trusted4997 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 16).take 3 = ["בכהן", "עומד", "שם"]) ∧
    (trusted4997 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestStandingThere
