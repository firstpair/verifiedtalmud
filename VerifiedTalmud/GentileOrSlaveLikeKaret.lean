import VerifiedTalmud.Catalog
/-! 45a:1. With ordinary prohibitions betrothal takes effect. The flags mark an ordinary prohibition and a gentile or slave. Since betrothal with a gentile or a slave does not take effect, it resembles relations punished by karet. The flag marks a gentile or slave. -/
namespace Talmud.GentileOrSlaveLikeKaret
open Catalog

def words : List String := ["מחייבי", "לאוין", "דתפסי", "בהו", "קדושין", "אבל", "הכא", "עובד", "כוכבים", "ועבד", "כיון", "דלא", "תפסי", "בהו", "קדושין", "כחייבי", "כריתות", "דמי"]

abbrev betrothalTakes (prohibition : Bool) (gentileOrSlave : Bool) : Bool := prohibition && !gentileOrSlave
abbrev likeKaret (gentileOrSlave : Bool) : Bool := gentileOrSlave

theorem textualCase (g : Bool) :
    ((words.drop 0).take 5 = ["מחייבי", "לאוין", "דתפסי", "בהו", "קדושין"]) ∧
    (betrothalTakes true g = !g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    ((words.drop 5).take 13 = ["אבל", "הכא", "עובד", "כוכבים", "ועבד", "כיון", "דלא", "תפסי", "בהו", "קדושין", "כחייבי", "כריתות", "דמי"]) ∧
    (likeKaret g = !(betrothalTakes true g)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.GentileOrSlaveLikeKaret
