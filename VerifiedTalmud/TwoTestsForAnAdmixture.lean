import VerifiedTalmud.Catalog
/-! 51b:1. The first branch treats the material as part of the body despite its external origin. This is a proposed test in the dilemma. The alternative looks to external origin. The comparison isolates the point of disagreement without deciding the question. -/
namespace Talmud.TwoTestsForAnAdmixture
open Catalog

def words : List String := ["שכבת", "זרע", "במעי", "אשה", "מהו", "מי", "אמרי'", "כיון", "דלא", "איתצר", "כי", "גופה", "דמי", "או", "דלמא", "כיון", "דמעלמא", "קאתי", "לא"]

abbrev separate742 (originTest externalOrigin formed : Bool) := if originTest then externalOrigin else formed

theorem textualCase  :
    ((words.drop 5).take 8 = ["מי", "אמרי'", "כיון", "דלא", "איתצר", "כי", "גופה", "דמי"]) ∧
    (separate742 false true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e f : Bool) :
    ((words.drop 13).take 6 = ["או", "דלמא", "כיון", "דמעלמא", "קאתי", "לא"]) ∧
    ((separate742 true e f = true ∧ separate742 false e f = false) ↔ e = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases f <;> decide

end Talmud.TwoTestsForAnAdmixture
