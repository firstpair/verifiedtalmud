import VerifiedTalmud.Catalog
/-! 78a:13. Witnesses who testified about killing a treifa are not executed when refuted; witnesses who are themselves treifa are. Flags: testimony about a treifa; the witnesses are treifa. Even refuted witnesses who are treifa are not executed. -/
namespace Talmud.TreifaWitnessesProvenFalse
open Catalog

def words : List String := ["ואמר", "רבא", "עדים", "שהעידו", "בטריפה", "והוזמו", "אין", "נהרגין", "עדי", "טריפה", "שהוזמו", "נהרגין", "רב", "אשי", "אמר", "אפילו", "עדי", "טריפה", "שהוזמו", "אין", "נהרגין", "לפי", "שאינן", "בזוממי", "זוממין"]

abbrev executedRava (aboutTreifa witnessesTreifa : Bool) := !aboutTreifa
abbrev executedAshi (aboutTreifa witnessesTreifa : Bool) := !aboutTreifa && !witnessesTreifa

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["ואמר", "רבא"]) else
  if p = «rav-ashi» then decide ((words.drop 12).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 0).take 8 = ["ואמר", "רבא", "עדים", "שהעידו", "בטריפה", "והוזמו", "אין", "נהרגין"]) ∧
    (executedRava true w = false ∧ executedRava false true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (a : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 12).take 9 = ["רב", "אשי", "אמר", "אפילו", "עדי", "טריפה", "שהוזמו", "אין", "נהרגין"]) ∧
    (executedAshi a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TreifaWitnessesProvenFalse
