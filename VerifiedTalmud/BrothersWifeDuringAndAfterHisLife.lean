import VerifiedTalmud.Catalog
/-! 55a:9–10. Both halves might speak of a paternal brother’s wife during her husband’s lifetime, with or without children; the childless case is already known from Rav Huna. The flags are a paternal brother, children, and the time after the husband’s death. One half could teach the wife with children after her husband’s death, who stays forbidden; only the childless widow of a paternal brother is released for levirate marriage. -/
namespace Talmud.BrothersWifeDuringAndAfterHisLife
open Catalog

def paragraph9 : List String := ["ואימא", "אידי", "ואידי", "באשת", "אח", "מן", "האב", "חדא", "דיש", "לה", "בנים", "בחיי", "בעלה", "וחדא", "דאין", "לה", "בנים", "בחיי", "בעלה", "אין", "לה", "בנים", "בחיי", "בעלה", "מדרב", "הונא", "נפקא"]
def paragraph10 : List String := ["ואימא", "אידי", "ואידי", "באשת", "אח", "מן", "האב", "חדא", "דיש", "לה", "בנים", "בחיי", "בעלה", "וחדא", "דיש", "לה", "בנים", "לאחר", "מיתת", "בעלה"]

def words : List String := paragraph9 ++ paragraph10
abbrev brothersWifeForbidden (paternal hasChildren afterDeath : Bool) := !afterDeath || hasChildren || !paternal

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 24).take 2 = ["מדרב", "הונא"]) else
  false

theorem textualCase (p c : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 7).take 12 = ["חדא", "דיש", "לה", "בנים", "בחיי", "בעלה", "וחדא", "דאין", "לה", "בנים", "בחיי", "בעלה"]) ∧
    (brothersWifeForbidden p c false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 40).take 7 = ["וחדא", "דיש", "לה", "בנים", "לאחר", "מיתת", "בעלה"]) ∧
    (brothersWifeForbidden true c true = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.BrothersWifeDuringAndAfterHisLife
