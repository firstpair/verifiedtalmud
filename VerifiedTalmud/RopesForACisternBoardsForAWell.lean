import VerifiedTalmud.Catalog
/-! 18a:3–4. Ḥananya: ropes around a cistern but not boards; flags: the water source is a well, the enclosure is of boards. Ḥananya is left unnamed: the catalog spells him חנניה and does not settle which Ḥananya he is. Yes: a cistern of collected rain is one law and a spring well another, and for a well Ḥananya permits boards. -/
namespace Talmud.RopesForACisternBoardsForAWell
open Catalog

def paragraph3 : List String := ["גמ׳", "לימא", "מתני'", "דלא", "כחנניא", "דתניא", "עושין", "פסין", "לבור", "וחבלין", "לשיירא", "וחנניא", "אומר", "חבלין", "לבור", "אבל", "לא", "פסין"]
def paragraph4 : List String := ["אפי'", "תימא", "חנניא", "בור", "לחוד", "באר", "לחוד"]

def words : List String := paragraph3 ++ paragraph4
abbrev hananyaAllows (isWell boards : Bool) : Bool := isWell || !boards

theorem textualCase  :
    ((words.drop 11).take 7 = ["וחנניא", "אומר", "חבלין", "לבור", "אבל", "לא", "פסין"]) ∧
    (hananyaAllows false true = false ∧ hananyaAllows false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 4 = ["בור", "לחוד", "באר", "לחוד"]) ∧
    (hananyaAllows true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RopesForACisternBoardsForAWell
