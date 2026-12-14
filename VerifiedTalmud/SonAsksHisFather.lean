import VerifiedTalmud.Catalog
/-! 45a:9. Rabbi Shimon son of Rabbi raised it before his father, Rabbi Yehuda HaNasi (“Rabbi”). A dilemma: the first flag marks a question raised, the second an answer already known. The verb בעא marks an open question. -/
namespace Talmud.SonAsksHisFather
open Catalog

def words : List String := ["בעא", "מיניה", "רבי", "שמעון", "בר", "רבי", "מרבי"]

abbrev askedOf (p : Person) : Option Person := if p = «rabbi-shimon-b-rabbi» then some «rabi» else none
abbrev dilemma (asked answered : Bool) : Bool := asked && !answered

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-rabbi» then decide ((words.drop 2).take 3 = ["רבי", "שמעון", "בר"]) else
  if p = «rabi» then decide ((words.drop 6).take 1 = ["מרבי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-rabbi» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 7 = ["בעא", "מיניה", "רבי", "שמעון", "בר", "רבי", "מרבי"]) ∧
    (askedOf «rabbi-shimon-b-rabbi» = some «rabi») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a k : Bool) :
    (inPassage «rabbi-shimon-b-rabbi» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 2 = ["בעא", "מיניה"]) ∧
    (dilemma a k = true ↔ (a = true ∧ k = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases k <;> decide

end Talmud.SonAsksHisFather
