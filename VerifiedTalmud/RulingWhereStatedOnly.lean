import VerifiedTalmud.Catalog
/-! 47a:5–6. The first flag is the general rule preferring Rabbi Yehuda and the second an explicit ruling. This is the model the next paragraph gives; the tanna opposing him is abbreviated and not modeled. The same flags. -/
namespace Talmud.RulingWhereStatedOnly
open Catalog

def paragraph5 : List String := ["ואמר", "רב", "חמא", "בר", "גוריא", "אמר", "רב", "הלכה", "כר\"ש", "ומאן", "פליג", "עליה", "ר\"י", "והא", "אמרת", "רבי", "יהודה", "ור\"ש", "הלכה", "כרבי", "יהודה"]
def paragraph6 : List String := ["ומאי", "קושיא", "דלמא", "הכא", "נמי", "היכא", "דאיתמר", "איתמר", "היכא", "דלא", "איתמר", "לא", "איתמר"]

def words : List String := paragraph5 ++ paragraph6
abbrev applies (_general stated : Bool) := stated

def inPassage (p : Person) : Bool :=
  if p = «rav-hama-b-gurya» then decide ((words.drop 2).take 3 = ["חמא", "בר", "גוריא"]) else
  if p = «rav» then decide ((words.drop 5).take 3 = ["אמר", "רב", "הלכה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 16).take 1 = ["יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-hama-b-gurya» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 18).take 3 = ["הלכה", "כרבי", "יהודה"]) ∧
    (applies true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g s : Bool) :
    (inPassage «rav-hama-b-gurya» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 26).take 8 = ["היכא", "דאיתמר", "איתמר", "היכא", "דלא", "איתמר", "לא", "איתמר"]) ∧
    (applies g s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases s <;> decide

end Talmud.RulingWhereStatedOnly
