import VerifiedTalmud.Catalog
/-! 76a:5. A true flag selects Ulla’s reading. The question is put to Rav Yehuda. His answer lies outside this paragraph. -/
namespace Talmud.CamelJointReading
open Catalog

def words : List String := ["אמר", "ליה", "עולא", "לרב", "יהודה", "בשלמא", "לדידי", "דאמינא", "כנגדו", "בגמל", "ניכר", "היינו", "דקתני", "וכן", "שניטל", "צומת", "הגידין", "אלא", "לדידך", "מאי", "וכן", "שניטל", "צומת", "הגידין"]

abbrev clauseFits (ullaReading : Bool) := ullaReading

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 2).take 1 = ["עולא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 2 = ["לרב", "יהודה"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 5).take 6 = ["בשלמא", "לדידי", "דאמינא", "כנגדו", "בגמל", "ניכר"]) ∧
    (clauseFits u = true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (a b : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 17).take 7 = ["אלא", "לדידך", "מאי", "וכן", "שניטל", "צומת", "הגידין"]) ∧
    (clauseFits a ≠ clauseFits b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.CamelJointReading
