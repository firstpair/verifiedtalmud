import VerifiedTalmud.Catalog
/-! 7a:9. The preceding exchange identifies Avimi as the original teacher. The ordered pairs record teacher and pupil, then visitor and host. The suggestion is to summon Hisda. Avimi’s preference for going himself is a reported expectation about recall. -/
namespace Talmud.AvimiVisitsHisStudentToRecallTheTractate
open Catalog

def words : List String := ["אבימי", "מסכתא", "איתעקרא", "איתעקר", "ליה", "ואתא", "קמיה", "דרב", "חסדא", "לאדכורי", "גמריה", "ולישלח", "ליה", "וליתי", "לגביה", "סבר", "הכי", "מסתייעא", "מילתא", "טפי"]

abbrev teaching := («avimi»,«rav-chisda»)
abbrev travels (summons : Bool) := if summons then («rav-chisda»,«avimi») else («avimi»,«rav-chisda»)

def inPassage (p : Person) : Bool :=
  if p = «avimi» then decide ((words.drop 0).take 1 = ["אבימי"]) else
  if p = «rav-chisda» then decide ((words.drop 7).take 2 = ["דרב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «avimi» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 0).take 11 = ["אבימי", "מסכתא", "איתעקרא", "איתעקר", "ליה", "ואתא", "קמיה", "דרב", "חסדא", "לאדכורי", "גמריה"]) ∧
    (teaching.1 ≠ teaching.2 ∧ travels false = teaching) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «avimi» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 11).take 4 = ["ולישלח", "ליה", "וליתי", "לגביה"] ∧
     (words.drop 15).take 5 = ["סבר", "הכי", "מסתייעא", "מילתא", "טפי"]) ∧
    (travels s = teaching.swap ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AvimiVisitsHisStudentToRecallTheTractate
