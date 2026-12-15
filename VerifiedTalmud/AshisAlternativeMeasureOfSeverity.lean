import VerifiedTalmud.Catalog
/-! 101a:14. Availability means immersion can participate in purification, without specifying its timing. Use a countermodel scoring only the lack of immersion. Ashi raises a possibility. -/
namespace Talmud.AshisAlternativeMeasureOfSeverity
open Catalog

def words : List String := ["אמר", "רב", "אשי", "מאן", "לימא", "לן", "דטומאת", "הגוף", "חמורה", "דלמא", "טומאת", "בשר", "חמורה", "דלית", "ליה", "טהרה", "במקוה"]

abbrev immersionAvailable (meat : Bool) := !meat
abbrev severity (meat : Bool) := if immersionAvailable meat then 0 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 13).take 4 = ["דלית", "ליה", "טהרה", "במקוה"]) ∧
    (immersionAvailable true = false ∧ immersionAvailable false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 9).take 4 = ["דלמא", "טומאת", "בשר", "חמורה"]) ∧
    (severity false < severity true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AshisAlternativeMeasureOfSeverity
