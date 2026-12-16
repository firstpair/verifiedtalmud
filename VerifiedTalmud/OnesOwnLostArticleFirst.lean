import VerifiedTalmud.Catalog
/-! 33a:7. Zero selects the finder, one the father. Only two competing claims are modeled. Two would select the teacher. The finder still tends to his own loss first. -/
namespace Talmud.OnesOwnLostArticleFirst
open Catalog

def words : List String := ["מתני׳", "אבדתו", "ואבדת", "אביו", "אבדתו", "קודמת", "אבדתו", "ואבדת", "רבו", "שלו", "קודם"]

abbrev priority508 (own teacher : Bool) := if own then 0 else if teacher then 2 else 1

theorem textualCase  :
    ((words.drop 1).take 5 = ["אבדתו", "ואבדת", "אביו", "אבדתו", "קודמת"]) ∧
    (priority508 true false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 5 = ["אבדתו", "ואבדת", "רבו", "שלו", "קודם"]) ∧
    (priority508 true true = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OnesOwnLostArticleFirst
