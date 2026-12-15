import VerifiedTalmud.Catalog
/-! 66b:10. The flags mark a male child and a young child. The cure helps girls too, so the Gemara asks why the mishna names boys. The same question for age: adults benefit too, so any case outside young boys prompts the question. -/
namespace Talmud.MadderKnotsBoysAndGirls
open Catalog

def words : List String := ["מאי", "איריא", "בנים", "אפי'", "בנות", "נמי", "מאי", "איריא", "קטנים", "אפי'", "גדולים", "נמי"]

abbrev namedInMishna (male young : Bool) : Bool := male && young
abbrev askedAbout (male young : Bool) : Bool := !namedInMishna male young

theorem textualCase (y : Bool) :
    ((words.drop 0).take 3 = ["מאי", "איריא", "בנים"]) ∧
    (askedAbout false y = true ∧ namedInMishna true true = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (m : Bool) :
    ((words.drop 6).take 3 = ["מאי", "איריא", "קטנים"]) ∧
    (askedAbout m false = true ∧ askedAbout true true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MadderKnotsBoysAndGirls
