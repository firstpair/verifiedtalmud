import VerifiedTalmud.Catalog
/-! 25a:13. If the cited implement is taken as the means of removal the citation fails the reported restriction, whatever manual preparation also occurred. The revised reading makes room for an implement. Compatibility with the rule in the passage still requires manual removal. -/
namespace Talmud.ForTheCleaverReading
open Catalog

def words : List String := ["ותולש", "את", "השער", "ובלבד", "שלא", "יזיזנו", "ממקומו:", "אמר", "רב", "אשי", "אמר", "ריש", "לקיש", "לא", "שנו", "אלא", "ביד", "אבל", "בכלי", "אסור", "והקתני", "עושה", "מקום", "בקופיץ", "מיכן", "ומיכן", "תני", "לקופיץ:"]

def compatible (instrumental : Bool) (manual : Bool) := manual && !instrumental

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 8).take 2 = ["רב", "אשי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 11).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (hand : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 13).take 7 = ["לא", "שנו", "אלא", "ביד", "אבל", "בכלי", "אסור"] ∧
     (words.drop 21).take 3 = ["עושה", "מקום", "בקופיץ"]) ∧
    (compatible true hand = false) := by
  refine ⟨by decide, ?_⟩
  cases hand <;> decide

theorem consequence (hand : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 26).take 2 = ["תני", "לקופיץ:"] ∧
     (words.drop 15).take 2 = ["אלא", "ביד"]) ∧
    (compatible false hand ≠ compatible true hand ↔ hand = true) := by
  refine ⟨by decide, ?_⟩
  cases hand <;> decide

end Talmud.ForTheCleaverReading
