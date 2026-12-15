import VerifiedTalmud.Catalog
/-! 4a:1. The proposed exemption from shofar relies on complete exclusion. Use the priestly case as a counterexample to the land-only test. Hold the monetary release and release of servants fixed as the baraita’s reply does. -/
namespace Talmud.PriestsAndTheThreeReleases
open Catalog

def words : List String := ["וגואלין", "לעולם", "אימא", "במצות", "ר\"ה", "נמי", "לא", "ליחייבו", "קמשמע", "לן", "נהי", "דליתנהו", "בהשמטת", "קרקע", "בהשמטת", "כספים", "בשילוח", "עבדים", "מיהא", "איתנהו:"]

abbrev included (land debts servants : Bool) := land || debts || servants

theorem textualCase  :
    ((words.drop 0).take 2 = ["וגואלין", "לעולם"] ∧
     (words.drop 2).take 8 = ["אימא", "במצות", "ר\"ה", "נמי", "לא", "ליחייבו", "קמשמע", "לן"]) ∧
    (included false true true ≠ false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    ((words.drop 10).take 4 = ["נהי", "דליתנהו", "בהשמטת", "קרקע"] ∧
     (words.drop 14).take 6 = ["בהשמטת", "כספים", "בשילוח", "עבדים", "מיהא", "איתנהו:"]) ∧
    (included l true true = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.PriestsAndTheThreeReleases
