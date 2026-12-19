import VerifiedTalmud.Catalog
/-! 93b:3. First or Yose. They said. -/
namespace Talmud.FirstTannaOrYose
open Catalog

def words : List String := ["אלא", "אי", "תנא", "קמא", "ור'", "יוסי", "אי", "ת\"ק", "ואמרו", "לו"]

abbrev asked5271 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["אלא", "אי", "תנא", "קמא", "ור'", "יוסי"]) ∧
    (asked5271 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 4 = ["אי", "ת\"ק", "ואמרו", "לו"]) ∧
    (asked5271 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstTannaOrYose
