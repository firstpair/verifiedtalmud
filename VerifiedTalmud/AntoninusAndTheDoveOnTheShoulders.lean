import VerifiedTalmud.Catalog
/-! 10a:14. One request they grant, two they do not; so Antoninus asks for one and has his son make the other. Antoninus spoke to Rabbi, Rabbi Yehuda HaNasi; the model holds only for that pair. Asveirus his son has no catalog entry. -/
namespace Talmud.AntoninusAndTheDoveOnTheShoulders
open Catalog

def words : List String := ["א\"ל", "אנטונינוס", "לרבי", "בעינא", "דימלוך", "אסוירוס", "ברי", "תחותי", "ותתעביד", "טבריא", "קלניא", "ואי", "אימא", "להו", "חדא", "עבדי", "תרי", "לא", "עבדי", "אייתי", "גברא", "ארכביה", "אחבריה", "ויהב", "ליה", "יונה", "לעילאי", "בידיה", "וא\"ל", "לתתאה", "אימר", "לעילא", "דלמפרח", "מן", "ידיה", "יונה", "אמר", "שמע", "מינה", "הכי", "קאמר", "לי", "את", "בעי", "מינייהו", "דאסוירוס", "ברי", "ימלוך", "תחותי", "ואימא", "ליה", "לאסוירוס", "דתעביד", "טבריא", "קלניא"]

abbrev senateGrants (requests : Nat) : Bool := decide (requests ≤ 1)
abbrev askedOf (p q : Person) : Bool := decide (p = «antoninus1» ∧ q = «rabi»)

def inPassage (p : Person) : Bool :=
  if p = «antoninus1» then decide ((words.drop 1).take 1 = ["אנטונינוס"]) else
  if p = «rabi» then decide ((words.drop 2).take 1 = ["לרבי"]) else
  false

theorem textualCase  :
    (inPassage «antoninus1» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 11).take 8 = ["ואי", "אימא", "להו", "חדא", "עבדי", "תרי", "לא", "עבדי"]) ∧
    (senateGrants 1 = true ∧ senateGrants 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «antoninus1» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 3 = ["א\"ל", "אנטונינוס", "לרבי"]) ∧
    (askedOf «antoninus1» «rabi» = true ∧ ∀ q : Person, askedOf «antoninus1» q = true → q = «rabi») := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  intro q h
  exact (of_decide_eq_true h).2

end Talmud.AntoninusAndTheDoveOnTheShoulders
