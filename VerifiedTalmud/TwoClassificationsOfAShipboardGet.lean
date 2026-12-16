import VerifiedTalmud.Catalog
/-! 7b:5. The local classification imposes neither part of the special declaration. The predicate tests only this requirement. Under the foreign classification the agent must attest to both writing and signing. The contradiction precedes its proposed resolutions. -/
namespace Talmud.TwoClassificationsOfAShipboardGet
open Catalog

def words : List String := ["תנא", "חדא", "המביא", "גט", "בספינה", "כמביא", "בא\"י", "ותניא", "אידך", "כמביא", "בחו\"ל"]

abbrev requires606 (abroad witnessedWriting witnessedSigning : Bool) := !abroad || (witnessedWriting && witnessedSigning)

theorem textualCase (w s : Bool) :
    ((words.drop 2).take 5 = ["המביא", "גט", "בספינה", "כמביא", "בא\"י"]) ∧
    (requires606 false w s = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

theorem consequence (w s : Bool) :
    ((words.drop 7).take 4 = ["ותניא", "אידך", "כמביא", "בחו\"ל"]) ∧
    (requires606 false w s ≠ requires606 true w s ↔ w = false ∨ s = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

end Talmud.TwoClassificationsOfAShipboardGet
