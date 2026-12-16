import VerifiedTalmud.Catalog
/-! 45b:5. The baraita first lists the paternal entrance. Without it the municipal gate is the ordinary alternative, subject to the stated majority exception. Compare the municipal gate with the gate associated with the second case. A gentile majority substitutes the court for each. -/
namespace Talmud.TheTwoGateRulesInTheBaraita
open Catalog

def words : List String := ["ת\"ר", "נערה", "המאורסה", "שזינתה", "סוקלין", "אותה", "על", "פתח", "בית", "אביה", "אין", "לה", "פתח", "בית", "האב", "סוקלין", "אותה", "על", "פתח", "שער", "העיר", "ההיא", "ובעיר", "שרובה", "עובדי", "כוכבים", "סוקלין", "אותה", "על", "פתח", "בית", "דין", "כיוצא", "בדבר", "אתה", "אומר", "העובד", "עבודת", "כוכבים", "סוקלין", "אותו", "על", "שער", "שעבד", "בו", "ובעיר", "שרובה", "עובדי", "כוכבים", "סוקלין", "אותו", "על", "פתח", "בית", "דין"]

abbrev fallback647 (majority : Bool) (gate : String) := if majority then "court" else gate
abbrev first647 (home majority : Bool) := if home then "home" else fallback647 majority "city"

theorem textualCase (m : Bool) :
    ((words.drop 10).take 12 = ["אין", "לה", "פתח", "בית", "האב", "סוקלין", "אותה", "על", "פתח", "שער", "העיר", "ההיא"]) ∧
    (first647 false m = "city" ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    ((words.drop 32).take 7 = ["כיוצא", "בדבר", "אתה", "אומר", "העובד", "עבודת", "כוכבים"] ∧
     (words.drop 45).take 10 = ["ובעיר", "שרובה", "עובדי", "כוכבים", "סוקלין", "אותו", "על", "פתח", "בית", "דין"]) ∧
    (first647 false m = fallback647 m "associated gate" ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TheTwoGateRulesInTheBaraita
