import VerifiedTalmud.Catalog
/-! 118b:12–13. The first flag marks impurity rather than preparation to receive it and the second Rabbi Yoḥanan’s view. A handle counts both for impurity and for preparation. -/
namespace Talmud.HandleForImpurityAndPreparation
open Catalog

def paragraph12 : List String := ["אמר", "רב", "חייא", "בר", "אשי", "אמר", "רב", "יש", "יד", "לטומאה", "ואין", "יד", "להכשר"]
def paragraph13 : List String := ["ור'", "יוחנן", "אמר", "יש", "יד", "לטומאה", "ולהכשר"]

def words : List String := paragraph12 ++ paragraph13
abbrev handCounts (forImpurity johananView : Bool) := forImpurity || johananView

def inPassage (p : Person) : Bool :=
  if p = «rav-chiya-b-ashi» then decide ((words.drop 1).take 4 = ["רב", "חייא", "בר", "אשי"]) else
  if p = «rav» then decide ((words.drop 0).take 2 = ["אמר", "רב"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 1 = ["יוחנן"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 6 = ["יש", "יד", "לטומאה", "ואין", "יד", "להכשר"]) ∧
    (handCounts i false = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i j : Bool) :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 4 = ["יש", "יד", "לטומאה", "ולהכשר"]) ∧
    (handCounts i true = true ∧ (handCounts i j = false ↔ i = false ∧ j = false)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases j <;> decide

end Talmud.HandleForImpurityAndPreparation
