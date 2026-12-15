import VerifiedTalmud.Catalog
/-! 129b:17. Follow the aligned explanation. Coordinates mark impurity of the detached olive-bulk of flesh and barley-grain-sized bone. Either proposed assignment selects one. Shimon treats both as pure on this proposed interpretation. The disagreement survives either assignment of the first opinion. -/
namespace Talmud.TwoPossibleDisputesOverTheLimb
open Catalog

def words : List String := ["השתא", "דאתית", "להכי", "בין", "תנא", "קמא", "לרבי", "שמעון", "נמי", "כזית", "בשר", "ועצם", "כשעורה", "איכא", "בינייהו:"]

abbrev firstView (boneOnly : Bool) := (!boneOnly,boneOnly)
abbrev shimon := (false,false)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 6).take 2 = ["לרבי", "שמעון"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 9).take 4 = ["כזית", "בשר", "ועצם", "כשעורה"]) ∧
    ((firstView b).1 ≠ (firstView b).2) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 5 = ["בין", "תנא", "קמא", "לרבי", "שמעון"] ∧
     (words.drop 13).take 2 = ["איכא", "בינייהו:"]) ∧
    (firstView b ≠ shimon) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TwoPossibleDisputesOverTheLimb
