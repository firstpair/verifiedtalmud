import VerifiedTalmud.Catalog
/-! 49b:1. Number stoning, burning, the sword and strangulation from zero to three in the order of the first opinion. Compare the two lists position by position. -/
namespace Talmud.FourDeathsTwoOrders
open Catalog

def words : List String := ["מתני׳", "ארבע", "מיתות", "נמסרו", "לבית", "דין", "סקילה", "שריפה", "הרג", "וחנק", "רבי", "שמעון", "אומר", "שריפה", "סקילה", "חנק", "והרג", "זו", "מצות", "הנסקלין:"]

abbrev firstOrder : List Nat := [0, 1, 2, 3]
abbrev shimonOrder : List Nat := [1, 0, 3, 2]

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 11).take 1 = ["שמעון"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 4 = ["סקילה", "שריפה", "הרג", "וחנק"]) ∧
    (firstOrder.length = 4 ∧ shimonOrder.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 10).take 7 = ["רבי", "שמעון", "אומר", "שריפה", "סקילה", "חנק", "והרג"]) ∧
    (List.zipWith (· == ·) firstOrder shimonOrder = [false, false, false, false]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourDeathsTwoOrders
