import VerifiedTalmud.Catalog
/-! 74b:15. Rabbis. To friend. -/
namespace Talmud.ManMaySayToFriend
open Catalog

def words : List String := ["תנו", "רבנן", "אומר", "אדם", "לחבירו"]

abbrev says5411 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["תנו", "רבנן"]) ∧
    (says5411 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["אומר", "אדם", "לחבירו"]) ∧
    (says5411 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ManMaySayToFriend
