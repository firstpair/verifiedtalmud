import VerifiedTalmud.Catalog
/-! 55b:11. Extract the description after the attribution. The utensils are from a ship. Model only the answer to the suitability question. No general test of municipal boundaries is inferred. -/
namespace Talmud.UseOfAnIslandHouse
open Catalog

def words : List String := ["בית", "שבים", "למאי", "חזי", "אמר", "רב", "פפא", "בית", "שעשוי", "לפנות", "בו", "כלים", "שבספינה"]

abbrev useClause := words.drop 7
abbrev usable (dwelling storage : Bool) := dwelling || storage

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 5).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 4 = ["בית", "שבים", "למאי", "חזי"] ∧
     (words.drop 4).take 9 = ["אמר", "רב", "פפא", "בית", "שעשוי", "לפנות", "בו", "כלים", "שבספינה"]) ∧
    (useClause = ["בית","שעשוי","לפנות","בו","כלים","שבספינה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 9).take 4 = ["לפנות", "בו", "כלים", "שבספינה"]) ∧
    (usable d true ≠ usable d false ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.UseOfAnIslandHouse
