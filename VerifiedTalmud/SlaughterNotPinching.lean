import VerifiedTalmud.Catalog
/-! 107a:13–14. The first flag marks a bird, the second that it was killed by pinching and not slaughter. Only pinching a bird is exempt in this derivation. -/
namespace Talmud.SlaughterNotPinching
open Catalog

def paragraph13 : List String := ["ורבי", "עקיבא", "האי", "דם", "יחשב", "מאי", "עביד", "ליה", "לרבות", "שחיטת", "העוף", "ורבי", "ישמעאל", "נפקא", "ליה", "(ויקרא", "יז,", "ג)", "מאו", "אשר", "ישחט"]
def paragraph14 : List String := ["ורבי", "עקיבא", "אמר", "לך", "ההוא", "מיבעי", "ליה", "על", "השוחט", "הוא", "חייב", "ולא", "על", "המולק", "ור'", "ישמעאל", "נפקא", "ליה", "מזה", "הדבר"]

def words : List String := paragraph13 ++ paragraph14
abbrev liable (bird pinched : Bool) := !(bird && pinched)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 3 = ["ורבי", "עקיבא", "האי"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 11).take 3 = ["ורבי", "ישמעאל", "נפקא"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 8).take 3 = ["לרבות", "שחיטת", "העוף"]) ∧
    (liable true false = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (b p : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 28).take 7 = ["על", "השוחט", "הוא", "חייב", "ולא", "על", "המולק"]) ∧
    (liable b p = false ↔ b = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases p <;> decide

end Talmud.SlaughterNotPinching
