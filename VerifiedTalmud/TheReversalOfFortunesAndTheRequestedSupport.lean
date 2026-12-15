import VerifiedTalmud.Catalog
/-! 16a:19. Put the petitioner first and the householder second. Formalize the stated reversal after refusal as a teaching. In the two-state model both positions change. This does not predict actual economic outcomes. -/
namespace Talmud.TheReversalOfFortunesAndTheRequestedSupport
open Catalog

def words : List String := ["כיוצא", "בדבר", "אתה", "אומר", "רש", "ואיש", "תככים", "נפגשו", "מאיר", "עיני", "שניהם", "ה'", "בשעה", "שעני", "הולך", "אצל", "בעל", "הבית", "ואמר", "פרנסני", "אם", "מפרנסו", "מוטב", "ואם", "לאו", "עשיר", "ורש", "נפגשו", "עושה", "כולם", "ה'", "מי", "שעשאו", "עשיר", "לזה", "עושה", "אותו", "עני", "עני", "לזה", "עושה", "אותו", "עשיר"]

inductive Means where | poor | rich deriving DecidableEq
abbrev reverseMeans (m : Means) := if m == .poor then Means.rich else .poor
abbrev afterRefusal (pair : Means × Means) := (reverseMeans pair.1, reverseMeans pair.2)

theorem textualCase  :
    ((words.drop 12).take 8 = ["בשעה", "שעני", "הולך", "אצל", "בעל", "הבית", "ואמר", "פרנסני"] ∧
     (words.drop 31).take 12 = ["מי", "שעשאו", "עשיר", "לזה", "עושה", "אותו", "עני", "עני", "לזה", "עושה", "אותו", "עשיר"]) ∧
    (afterRefusal (.poor,.rich) = (.rich,.poor)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Means) :
    ((words.drop 35).take 8 = ["עושה", "אותו", "עני", "עני", "לזה", "עושה", "אותו", "עשיר"]) ∧
    (reverseMeans a ≠ reverseMeans b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TheReversalOfFortunesAndTheRequestedSupport
