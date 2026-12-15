import VerifiedTalmud.Catalog
/-! 41b:7–9. The heir needs no claim, but he still needs proof, as Rabbi Ḥiyya holds. The first flag is that the land came by inheritance; the second that Rabbi Ḥiyya’s view is followed. Abaye says it is the same as testimony of the sale; Rava says a person inspects land and does not buy it. The first flag is that the seller was seen in the house; the second that Abaye’s view is followed. -/
namespace Talmud.RavaFollowsRabbiHiyyaOnProof
open Catalog

def paragraph7 : List String := ["אמר", "רבא", "כוותיה", "דר'", "חייא", "מסתברא", "דקתני", "הבא", "משום", "ירושה", "אינו", "צריך", "טענה", "טענה", "הוא", "דלא", "בעי", "הא", "ראיה", "בעי"]
def paragraph8 : List String := ["ודלמא", "לא", "ראיה", "בעי", "ולא", "טענה", "בעי", "ואיבעית", "אימא", "שאני", "לוקח", "דלא", "שדי", "זוזי", "בכדי"]
def paragraph9 : List String := ["איבעיא", "להו", "נראה", "בו", "מאי", "אמר", "אביי", "היא", "היא", "רבא", "אמר", "עביד", "איניש", "דסיאר", "ארעיה", "ולא", "זבין:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev needsProof (inheritance hiyya : Bool) : Bool := inheritance && hiyya
abbrev seenSuffices (seenInHouse abayeView : Bool) : Bool := seenInHouse && abayeView

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 3).take 2 = ["דר'", "חייא"]) else
  if p = «abaye» then decide ((words.drop 40).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 2).take 4 = ["כוותיה", "דר'", "חייא", "מסתברא"]) ∧
    (needsProof true true = true ∧ needsProof i false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 40).take 11 = ["אמר", "אביי", "היא", "היא", "רבא", "אמר", "עביד", "איניש", "דסיאר", "ארעיה", "ולא"]) ∧
    (seenSuffices true true = true ∧ seenSuffices s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RavaFollowsRabbiHiyyaOnProof
