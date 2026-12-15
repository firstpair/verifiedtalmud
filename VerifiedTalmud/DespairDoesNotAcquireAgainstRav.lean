import VerifiedTalmud.Catalog
/-! 68a:10–12. The first flag marks the view that the owner’s despair transfers ownership, the second that the thief sold the animal. If despair acquired, he would be selling his own and would not pay the fourfold or fivefold payment. The flags are as before. Since he pays, despair does not acquire, which is difficult for Rav; then the payment follows the sale. -/
namespace Talmud.DespairDoesNotAcquireAgainstRav
open Catalog

def paragraph10 : List String := ["אלא", "פשיטא", "לאחר", "יאוש", "ואי", "ס\"ד", "יאוש", "קונה", "אמאי", "משלם", "תשלומי", "ד'", "וה'", "דידיה", "הוא", "דזבין"]
def paragraph11 : List String := ["ותו", "דקתני", "רישא", "גנב", "ובא", "אחר", "וגנבו", "ראשון", "משלם", "תשלומי", "כפל", "והשני", "אין", "משלם", "אלא", "קרן"]
def paragraph12 : List String := ["מכדי", "לאחר", "יאוש", "קיימינן", "ואי", "ס\"ד", "יאוש", "קונה", "שני", "אמאי", "אינו", "משלם", "אלא", "קרן", "אלא", "לאו", "ש\"מ", "יאוש", "לא", "קני", "וקשיא", "לרב"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev paysFourOrFive (despairAcquires sold : Bool) : Bool := !despairAcquires && sold

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 53).take 1 = ["לרב"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 13).take 3 = ["דידיה", "הוא", "דזבין"]) ∧
    (paysFourOrFive true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 49).take 5 = ["יאוש", "לא", "קני", "וקשיא", "לרב"]) ∧
    (paysFourOrFive false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.DespairDoesNotAcquireAgainstRav
