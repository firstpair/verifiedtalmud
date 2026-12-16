import VerifiedTalmud.Catalog
/-! 80a:13. The husband proposes transferring his right to the produce alone. Distinguish that sale from retaining the produce for the household. The alternative completed on 80b limits the enactment to household benefit. The question itself leaves the sale unsettled. -/
namespace Talmud.ThePurposeOfTheProduceRight
open Catalog

def words : List String := ["איבעיא", "להו", "בעל", "שמכר", "קרקע", "לפירות", "מהו", "מי", "אמרינן", "מאי", "דקני", "(לה)", "אקני", "או", "דלמא", "כי", "תקינו", "ליה", "רבנן", "פירות", "לבעל"]

abbrev use664 (transferable home : Bool) := home || transferable

theorem textualCase (t : Bool) :
    ((words.drop 2).take 11 = ["בעל", "שמכר", "קרקע", "לפירות", "מהו", "מי", "אמרינן", "מאי", "דקני", "(לה)", "אקני"]) ∧
    (use664 t false = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (h : Bool) :
    ((words.drop 13).take 8 = ["או", "דלמא", "כי", "תקינו", "ליה", "רבנן", "פירות", "לבעל"]) ∧
    (use664 true h ≠ use664 false h ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ThePurposeOfTheProduceRight
