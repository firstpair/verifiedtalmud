import VerifiedTalmud.Catalog
/-! 16a:11. After betrothal. Before. -/
namespace Talmud.RapedAfterBetrothal
open Catalog

def words : List String := ["אלא", "אהא", "הנושא", "את", "האשה", "ולא", "מצא", "לה", "בתולים", "היא", "אומרת", "משארסתני", "נאנסתי", "ונסתחפה", "שדהו", "והוא", "אומר", "לא", "כי", "אלא", "עד", "שלא", "אירסתיך"]

abbrev claims5358 : Bool := true

theorem textualCase  :
    ((words.drop 11).take 4 = ["משארסתני", "נאנסתי", "ונסתחפה", "שדהו"]) ∧
    (claims5358 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 6 = ["לא", "כי", "אלא", "עד", "שלא", "אירסתיך"]) ∧
    (claims5358 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RapedAfterBetrothal
