import VerifiedTalmud.Catalog
/-! 10b:9. A true flag selects Rabbi Shimon’s view and a false flag Rabbi Yehuda’s. The teaching records exactly these two positions. -/
namespace Talmud.NeckBrokenBenefit
open Catalog

def words : List String := ["איתיביה", "לא", "רצה", "לפדותו", "עורפו", "בקופיץ", "מאחוריו", "וקוברו", "ואסור", "בהנאה", "דברי", "רבי", "יהודה", "ורבי", "שמעון", "מתיר"]

abbrev permits (shimon : Bool) := shimon

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 12).take 1 = ["יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 14).take 1 = ["שמעון"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 8).take 5 = ["ואסור", "בהנאה", "דברי", "רבי", "יהודה"]) ∧
    (permits s = false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 13).take 3 = ["ורבי", "שמעון", "מתיר"]) ∧
    (permits a ≠ permits b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.NeckBrokenBenefit
