import VerifiedTalmud.Catalog
/-! 85a:4. Avimi sends the funds with Ḥama. The latter pays first and requests the written instrument afterward. Assume a single payment that could be attributed to either debt. Credit to a side debt leaves the documented debt unpaid in their account. -/
namespace Talmud.AvimisPaymentBeforeTheReceipt
open Catalog

def words : List String := ["אבימי", "בריה", "דרבי", "אבהו", "הוו", "מסקי", "ביה", "זוזי", "בי", "חוזאי", "שדרינהו", "ביד", "חמא", "בריה", "דרבה", "בר", "אבהו", "אזל", "פרעינהו", "אמר", "להו", "הבו", "לי", "שטרא", "אמרו", "ליה", "סיטראי", "נינהו"]

abbrev delegation := («avimi-b-abbahu»,«rav-hama-b-rabbah-b-abahu»)
abbrev credited (payment sideDebt : Bool) := payment && !sideDebt

def inPassage (p : Person) : Bool :=
  if p = «avimi-b-abbahu» then decide ((words.drop 0).take 4 = ["אבימי", "בריה", "דרבי", "אבהו"]) else
  if p = «rav-hama-b-rabbah-b-abahu» then decide ((words.drop 12).take 5 = ["חמא", "בריה", "דרבה", "בר", "אבהו"]) else
  false

theorem textualCase  :
    (inPassage «avimi-b-abbahu» = true ∧
     inPassage «rav-hama-b-rabbah-b-abahu» = true ∧
     (words.drop 10).take 7 = ["שדרינהו", "ביד", "חמא", "בריה", "דרבה", "בר", "אבהו"] ∧
     (words.drop 17).take 7 = ["אזל", "פרעינהו", "אמר", "להו", "הבו", "לי", "שטרא"]) ∧
    (delegation.1 = «avimi-b-abbahu» ∧ delegation.2 = «rav-hama-b-rabbah-b-abahu» ∧ delegation.1 ≠ delegation.2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «avimi-b-abbahu» = true ∧
     inPassage «rav-hama-b-rabbah-b-abahu» = true ∧
     (words.drop 24).take 4 = ["אמרו", "ליה", "סיטראי", "נינהו"]) ∧
    (credited true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AvimisPaymentBeforeTheReceipt
