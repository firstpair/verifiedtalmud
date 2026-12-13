import VerifiedTalmud.Catalog
/-! 46a:1. For a valuation expressed as two equal units, the full obligation in Rabbi Yose’s view exceeds the half by exactly the original half. The two monetary amounts can coincide only for zero valuation. For positive half-values the full assessment is strictly larger. -/
namespace Talmud.HalfAnAssessment
open Catalog

def words : List String := ["רב", "פפא", "אמר", "מאי", "בעל", "לוקה", "דקתני", "התם", "ממון", "וקרי", "ליה", "לממון", "מלקות", "אין", "והא", "תנן", "האומר", "חצי", "ערכי", "עלי", "נותן", "חצי", "ערכו", "רבי", "יוסי", "בר'", "יהודה", "אומר", "לוקה", "ונותן", "ערך", "שלם", "לוקה", "אמאי", "אמר", "רב", "פפא", "לוקה", "בערך", "שלם"]

def full (half : Nat) := 2*half

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 2 = ["רב", "פפא"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 23).take 4 = ["רבי", "יוסי", "בר'", "יהודה"]) else
  false

theorem textualCase (h : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 16).take 7 = ["האומר", "חצי", "ערכי", "עלי", "נותן", "חצי", "ערכו"] ∧
     (words.drop 23).take 9 = ["רבי", "יוסי", "בר'", "יהודה", "אומר", "לוקה", "ונותן", "ערך", "שלם"]) ∧
    (full h - h = h) := by
  refine ⟨by decide, ?_⟩
  unfold full
  omega

theorem consequence (h : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 34).take 6 = ["אמר", "רב", "פפא", "לוקה", "בערך", "שלם"]) ∧
    ((full h = h ↔ h = 0) ∧ (0 < h → h < full h)) := by
  refine ⟨by decide, ?_⟩
  unfold full
  omega

end Talmud.HalfAnAssessment
