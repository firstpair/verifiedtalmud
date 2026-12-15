import VerifiedTalmud.Catalog
/-! 100a:3. Follow the aligned comparison. Proximity supplies news of divorce and frequent visitors prevent seclusion. Treat distance and frequency as independent binary features of a granary. -/
namespace Talmud.TwoConcernsAtTheGranary
open Catalog

def words : List String := ["מאי", "בינייהו", "איכא", "בינייהו", "בי", "דרי", "דמקרב", "למתא", "ולא", "שכיחי", "בהו", "אינשי", "אי", "נמי", "דמרחק", "ושכיחי", "בה", "אינשי"]

abbrev uncertainty (near : Bool) := !near
abbrev isolation (busy : Bool) := !busy

theorem textualCase (n b : Bool) :
    ((words.drop 4).take 8 = ["בי", "דרי", "דמקרב", "למתא", "ולא", "שכיחי", "בהו", "אינשי"]) ∧
    ((isolation b = true ∧ uncertainty n = false) ↔ n = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases b <;> decide

theorem consequence (n b : Bool) :
    ((words.drop 12).take 6 = ["אי", "נמי", "דמרחק", "ושכיחי", "בה", "אינשי"]) ∧
    (uncertainty n ≠ isolation b ↔ (n = true ∧ b = false) ∨ (n = false ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases b <;> decide

end Talmud.TwoConcernsAtTheGranary
