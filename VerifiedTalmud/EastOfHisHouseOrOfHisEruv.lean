import VerifiedTalmud.Catalog
/-! 60b:2–3. The flags mark that he stands east and that his house is east. It first assumed that east means east of his house, the same side. When the house is two thousand cubits away and the eiruv farther; two thousand is within the limit, more is not. -/
namespace Talmud.EastOfHisHouseOrOfHisEruv
open Catalog

def paragraph2 : List String := ["גמ׳", "קא", "סלקא", "דעתך", "למזרח", "למזרח", "ביתו", "למערב", "למערב", "ביתו"]
def paragraph3 : List String := ["בשלמא", "הימנו", "ולביתו", "אלפים", "אמה", "ולעירובו", "יתר", "מכאן", "משכחת", "לה", "דמטי", "לביתיה", "ולא", "מטי", "לעירובו", "אלא", "הימנו", "ולעירובו", "אלפים", "אמה", "ולביתו", "יתר", "מכאן", "היכי", "משכחת", "לה"]

def words : List String := paragraph2 ++ paragraph3
abbrev sameSide (standsEast houseEast : Bool) : Bool := standsEast == houseEast
abbrev reaches (cubits : Nat) : Bool := decide (cubits ≤ 2000)

theorem textualCase (a b : Bool) :
    ((words.drop 4).take 6 = ["למזרח", "למזרח", "ביתו", "למערב", "למערב", "ביתו"]) ∧
    (sameSide a b = true ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    ((words.drop 11).take 7 = ["הימנו", "ולביתו", "אלפים", "אמה", "ולעירובו", "יתר", "מכאן"]) ∧
    (reaches 2000 = true ∧ reaches 2001 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EastOfHisHouseOrOfHisEruv
