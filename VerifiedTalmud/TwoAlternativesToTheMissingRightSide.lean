import VerifiedTalmud.Catalog
/-! 45b:19. Assume the specified right member is absent. The options are its former place or the corresponding left member. Record only the alternative expressly prescribed by each sage. Eliezer names the place and Shimon the left side. -/
namespace Talmud.TwoAlternativesToTheMissingRightSide
open Catalog

def words : List String := ["תנאי", "היא", "דתנן", "אין", "לו", "בהן", "יד", "בהן", "רגל", "אזן", "ימנית", "אין", "לו", "טהרה", "עולמית", "רבי", "אליעזר", "אומר", "נותן", "על", "מקומו", "ויוצא", "רבי", "שמעון", "אומר", "נותן", "על", "שמאלו", "ויוצא:"]

abbrev fulfills128 (placeAllowed leftAllowed useLeft : Bool) := if useLeft then leftAllowed else placeAllowed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 15).take 2 = ["רבי", "אליעזר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 22).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 11).take 4 = ["אין", "לו", "טהרה", "עולמית"]) ∧
    (fulfills128 false false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 15).take 7 = ["רבי", "אליעזר", "אומר", "נותן", "על", "מקומו", "ויוצא"] ∧
     (words.drop 22).take 7 = ["רבי", "שמעון", "אומר", "נותן", "על", "שמאלו", "ויוצא:"]) ∧
    (fulfills128 true false l = !l ∧ fulfills128 false true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.TwoAlternativesToTheMissingRightSide
