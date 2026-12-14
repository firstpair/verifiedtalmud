import VerifiedTalmud.Catalog
/-! 163a:7–8. The number is the gap in lines; the flag marks a gap between the text and the witnesses. Rav: only there; between the witnesses and the court’s ratification even a large gap is valid. With the same number and flag: forgery seems possible in both gaps, yet a one-line gap above the witnesses does not void the document and nothing below them does. The Gemara goes on to explain the difference. -/
namespace Talmud.GapBelowTheWitnesses
open Catalog

def paragraph7 : List String := ["אמר", "רב", "לא", "שנו", "אלא", "בין", "עדים", "לכתב", "אבל", "בין", "עדים", "לאשרתא", "אפילו", "טובא", "נמי", "כשר"]
def paragraph8 : List String := ["מאי", "שנא", "בין", "עדים", "לכתב", "דלמא", "מזייף", "וכתב", "מאי", "דבעי", "וחתימי", "סהדי", "בין", "עדים", "לאשרתא", "נמי", "מזייף", "וכתב", "מאי", "דבעי", "וחתימי", "סהדי"]

def words : List String := paragraph7 ++ paragraph8
abbrev voidByGap (lines : Nat) (aboveWitnesses : Bool) : Bool := aboveWitnesses && decide (lines ≥ 2)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["אמר", "רב", "לא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 2).take 6 = ["לא", "שנו", "אלא", "בין", "עדים", "לכתב"]) ∧
    (voidByGap (n + 2) true = true ∧ voidByGap n false = false) := by
  refine ⟨by decide, ?_⟩
  simp [voidByGap]

theorem consequence (n : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 16).take 7 = ["מאי", "שנא", "בין", "עדים", "לכתב", "דלמא", "מזייף"]) ∧
    (voidByGap 1 true = false ∧ voidByGap (n + 10) false = false) := by
  refine ⟨by decide, ?_⟩
  simp [voidByGap]

end Talmud.GapBelowTheWitnesses
