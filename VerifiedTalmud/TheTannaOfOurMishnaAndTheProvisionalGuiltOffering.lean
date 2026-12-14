import VerifiedTalmud.Catalog
/-! 14b:16–17. The first flag says the tanna of our mishna is followed, the second that the doubt is between two pieces of which one is forbidden. The baraita obliges a provisional guilt offering whatever the kind of doubt. The tanna of our mishna requires a piece taken from two pieces, one permitted and one forbidden, for a provisional guilt offering; a single doubtful act of intercourse is not such a case. -/
namespace Talmud.TheTannaOfOurMishnaAndTheProvisionalGuiltOffering
open Catalog

def paragraph16 : List String := ["נמצא", "על", "שלה", "לאחר", "זמן", "וכו'", "תנא", "וחייבין", "אשם", "תלוי", "ותנא", "דידן", "מ\"ט"]
def paragraph17 : List String := ["בעינן", "חתיכה", "משתי", "חתיכות"]

def words : List String := paragraph16 ++ paragraph17
abbrev liableAshamTaluy (ourTanna twoPieces : Bool) : Bool := !ourTanna || twoPieces

theorem textualCase (t : Bool) :
    ((words.drop 6).take 4 = ["תנא", "וחייבין", "אשם", "תלוי"]) ∧
    (liableAshamTaluy false t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    ((words.drop 13).take 4 = ["בעינן", "חתיכה", "משתי", "חתיכות"]) ∧
    (liableAshamTaluy true false = false ∧ liableAshamTaluy true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTannaOfOurMishnaAndTheProvisionalGuiltOffering
