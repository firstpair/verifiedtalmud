import VerifiedTalmud.Catalog
/-! 24a:5. A true flag means the trees are planted in rows. Compare the two rules for the same enclosure. -/
namespace Talmud.PlantedRowsCondition
open Catalog

def words : List String := ["נטע", "רובו", "הרי", "הוא", "כחצר", "ומותר:", "אמר", "רב", "יהודה", "אמר", "אבימי", "והוא", "שעשויין", "אצטבלאות", "ורב", "נחמן", "אמר", "אע\"פ", "שאין", "עשויין", "אצטבלאות"]

abbrev avimiPermits (rows : Bool) := rows
abbrev nahmanPermits (_rows : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 8).take 1 = ["יהודה"]) else
  if p = «avimi» then decide ((words.drop 10).take 1 = ["אבימי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 15).take 1 = ["נחמן"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «avimi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 11).take 3 = ["והוא", "שעשויין", "אצטבלאות"]) ∧
    (avimiPermits r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «avimi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 17).take 4 = ["אע\"פ", "שאין", "עשויין", "אצטבלאות"]) ∧
    (avimiPermits r ≠ nahmanPermits r ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.PlantedRowsCondition
