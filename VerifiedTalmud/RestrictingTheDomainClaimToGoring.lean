import VerifiedTalmud.Catalog
/-! 19b:2. After the possible retraction, the other answer confines Rabbi Yoḥanan’s statement to goring. Compare liability for half damages in the two domains under that reading. Hold the other liability conditions fixed. The aligned explanation exempts propelled pebbles on a public way. -/
namespace Talmud.RestrictingTheDomainClaimToGoring
open Catalog

def words : List String := ["והאמרת", "עקירה", "אין", "כאן", "הנחה", "יש", "כאן", "א\"ל", "הדרי", "בי", "איבעית", "אימא", "כי", "אמר", "רבי", "יוחנן", "אקרן"]

abbrev half1379 (horn publicWay : Bool) := horn || !publicWay

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 9 = ["הדרי", "בי", "איבעית", "אימא", "כי", "אמר", "רבי", "יוחנן", "אקרן"]) ∧
    (half1379 h true = half1379 h false ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 5 = ["כי", "אמר", "רבי", "יוחנן", "אקרן"]) ∧
    (half1379 true p ≠ half1379 false p ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.RestrictingTheDomainClaimToGoring
