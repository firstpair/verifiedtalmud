import VerifiedTalmud.Catalog
/-! 133b:8. Where there was no initial authorization to override Shabbat, both the narrow and the unrestricted reading support the objection. The reply raises a possibility. Failure of the analogy leaves the ruling in the second case open. -/
namespace Talmud.TheScopeOfYoseisShabbatComparison
open Catalog

def words : List String := ["ממאי", "דילמא", "עד", "כאן", "לא", "קאמר", "ר'", "יוסי", "התם", "דלא", "ניתנה", "שבת", "לידחות", "אבל", "הכא", "דניתנה", "שבת", "לידחות", "הכי", "נמי"]

abbrev excludes (limited overrideGranted : Bool) := !limited || !overrideGranted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 6).take 2 = ["ר'", "יוסי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 1).take 12 = ["דילמא", "עד", "כאן", "לא", "קאמר", "ר'", "יוסי", "התם", "דלא", "ניתנה", "שבת", "לידחות"]) ∧
    (excludes l false = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 13).take 7 = ["אבל", "הכא", "דניתנה", "שבת", "לידחות", "הכי", "נמי"]) ∧
    (excludes false o ≠ excludes true o ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TheScopeOfYoseisShabbatComparison
