import VerifiedTalmud.Catalog
/-! 42a:8. Use true for before sunrise and false for during sunrise. The two reports fail agreement regardless of which witness speaks first. With the first report fixed, reconciliation requires reclassifying the second as before sunrise. The passage declines that reinterpretation. -/
namespace Talmud.ConflictingSunriseTestimony
open Catalog

def words : List String := ["פשיטא", "אלא", "אחד", "אומר", "קודם", "הנץ", "ואחד", "אומר", "בתוך", "הנץ", "הא", "נמי", "פשיטא", "מהו", "דתימא", "הא", "בגילויא", "קאי", "וזהרורי", "בעלמא", "הוא", "דחזא", "קמ\"ל:"]

abbrev agree149 (beforeA beforeB : Bool) := beforeA == beforeB

theorem textualCase  :
    ((words.drop 2).take 8 = ["אחד", "אומר", "קודם", "הנץ", "ואחד", "אומר", "בתוך", "הנץ"]) ∧
    (agree149 true false = false ∧ agree149 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (revised : Bool) :
    ((words.drop 13).take 10 = ["מהו", "דתימא", "הא", "בגילויא", "קאי", "וזהרורי", "בעלמא", "הוא", "דחזא", "קמ\"ל:"]) ∧
    (agree149 true revised = true ↔ revised = true) := by
  refine ⟨by decide, ?_⟩
  cases revised <;> decide

end Talmud.ConflictingSunriseTestimony
