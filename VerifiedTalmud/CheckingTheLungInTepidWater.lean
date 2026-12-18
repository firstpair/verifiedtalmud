import VerifiedTalmud.Catalog
/-! 47b:10. Temperatures: 0 cold, 1 tepid, 2 hot. Bubbling means a perforation. -/
namespace Talmud.CheckingTheLungInTepidWater
open Catalog

def words : List String := ["בחמימי", "לא", "דכווצי", "בקרירי", "לא", "דמטרשי", "אלא", "בדקינן", "לה", "בפשורי", "אי", "מבצבצא", "טרפה", "ואי", "לא", "כשרה", "תתאה", "אינקיב", "עילאה", "לא", "אינקיב", "והאי", "דאוושא", "זיקא", "דביני", "וביני", "הוא"]

abbrev usable2503 (temp : Nat) : Bool := temp == 1
abbrev tereifa2503 (bubbles : Bool) : Bool := bubbles

theorem textualCase  :
    ((words.drop 0).take 6 = ["בחמימי", "לא", "דכווצי", "בקרירי", "לא", "דמטרשי"]) ∧
    (usable2503 1 = true ∧ usable2503 0 = false ∧ usable2503 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 6 = ["אי", "מבצבצא", "טרפה", "ואי", "לא", "כשרה"]) ∧
    (tereifa2503 true = true ∧ tereifa2503 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CheckingTheLungInTepidWater
