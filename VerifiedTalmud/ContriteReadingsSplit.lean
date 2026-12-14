import VerifiedTalmud.Catalog
/-! 5a:7. A flag records which reading a sage gave. The wording gives one reading to each. Both assignments satisfy the wording, so the model is symmetric. -/
namespace Talmud.ContriteReadingsSplit
open Catalog

def words : List String := ["(ישעיהו", "נז,", "טו)", "ואת", "דכא", "ושפל", "רוח", "רב", "הונא", "ורב", "חסדא", "חד", "אמר", "אתי", "דכא", "וחד", "אמר", "אני", "את", "דכא"]

abbrev fits (a b : Bool) := a != b

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 8).take 1 = ["הונא"]) else
  if p = «rav-chisda» then decide ((words.drop 10).take 1 = ["חסדא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 11).take 9 = ["חד", "אמר", "אתי", "דכא", "וחד", "אמר", "אני", "את", "דכא"]) ∧
    (fits a b = true ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 7).take 4 = ["רב", "הונא", "ורב", "חסדא"]) ∧
    (fits a b = fits b a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ContriteReadingsSplit
