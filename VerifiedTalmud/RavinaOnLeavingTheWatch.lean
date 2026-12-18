import VerifiedTalmud.Catalog
/-! 18a:9. Ravina explains the preceding rule for two guards. Ben Azzai is the second opinion as identified in 18a:8 and the aligned explanation of 18a:9. Assume no other impediment. Count the minimum remaining guard under the two positions. On land one stays behind under either view. -/
namespace Talmud.RavinaOnLeavingTheWatch
open Catalog

def words : List String := ["מאי", "בינייהו", "אמר", "רבינא", "חוששין", "לעכברים", "איכא", "בינייהו", "מר", "סבר", "חיישינן", "ומר", "סבר", "לא", "חיישינן:"]

abbrev together1468 (boat benAzzai : Bool) := boat && benAzzai
abbrev watchers1468 (boat benAzzai : Bool) : Nat := if together1468 boat benAzzai then 0 else 1

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 3).take 1 = ["רבינא"]) else
  if p = «shimon-b-azzai» then decide ((words.drop 11).take 4 = ["ומר", "סבר", "לא", "חיישינן:"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     (words.drop 4).take 4 = ["חוששין", "לעכברים", "איכא", "בינייהו"]) ∧
    (together1468 b true ≠ together1468 b false ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     (words.drop 8).take 7 = ["מר", "סבר", "חיישינן", "ומר", "סבר", "לא", "חיישינן:"]) ∧
    (watchers1468 false a = 1 ∧ (watchers1468 true a = 0 ↔ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RavinaOnLeavingTheWatch
