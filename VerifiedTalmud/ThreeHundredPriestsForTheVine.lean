import VerifiedTalmud.Catalog
/-! 29b:1. Three hundred, by the report of Rabbi Elazar son of Rabbi Tzadok, who is left unnamed because the catalog has two identical entries for him; the English notes the number is an exaggeration. The first flag marks a donation of gold leaf or grape, the second that it was hung on the vine. -/
namespace Talmud.ThreeHundredPriestsForTheVine
open Catalog

def words : List String := ["או", "גרגיר", "או", "אשכול", "מביא", "ותולה", "בה", "אמר", "ר'", "אלעזר", "ברבי", "צדוק", "מעשה", "היה", "ונמנו", "עליה", "שלש", "מאות", "כהנים", "לפנותה"]

abbrev enlisted (priests : Nat) : Bool := priests == 300
abbrev hangs (gift onVine : Bool) : Bool := gift && onVine

theorem textualCase  :
    ((words.drop 14).take 6 = ["ונמנו", "עליה", "שלש", "מאות", "כהנים", "לפנותה"]) ∧
    (enlisted 300 = true ∧ enlisted 299 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    ((words.drop 0).take 7 = ["או", "גרגיר", "או", "אשכול", "מביא", "ותולה", "בה"]) ∧
    (hangs true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ThreeHundredPriestsForTheVine
