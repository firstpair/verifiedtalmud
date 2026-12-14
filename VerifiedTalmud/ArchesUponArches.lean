import VerifiedTalmud.Catalog
/-! 121b:5. The flags record arches upon arches, Rabbi Meir’s view, and arches of marble. Rav Kahana gives the explanation; he is not linked because several sages bear the name. The same flags. The Rabbis say marble gives no hold; Rabbi Meir says it is impossible that he did not cling and doze a little. -/
namespace Talmud.ArchesUponArches
open Catalog

def words : List String := ["ורבי", "מאיר", "מאי", "טעמא", "אמר", "רב", "כהנא", "כיפין", "על", "גב", "כיפין", "הוו", "ורבנן", "דשישא", "הוו", "ור\"מ", "א\"א", "דלא", "מסריך", "וניים", "פורתא"]

abbrev survivedNaturally (arches meirView marble : Bool) := arches && (meirView || !marble)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 2 = ["ורבי", "מאיר"]) else
  false

theorem textualCase (a v m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 7).take 5 = ["כיפין", "על", "גב", "כיפין", "הוו"]) ∧
    (survivedNaturally a v m = true → a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases v <;> cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 17).take 4 = ["דלא", "מסריך", "וניים", "פורתא"]) ∧
    (survivedNaturally true true m = true ∧ (survivedNaturally true false m = true ↔ m = false)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ArchesUponArches
