import VerifiedTalmud.Catalog
/-! 29b:13. Because its righteous are few; the flag says whether the question is the bent head. The righteous bow their heads over their deeds. -/
namespace Talmud.WorldToComeWithYod
open Catalog

def words : List String := ["מפני", "מה", "נברא", "העולם", "הבא", "ביו\"ד", "מפני", "שצדיקים", "שבו", "מועטים", "ומפני", "מה", "כפוף", "ראשו", "מפני", "שצדיקים", "שבו", "כפוף", "ראשיהם", "מפני", "מעשיהן", "שאינן", "דומין", "זה", "לזה"]

abbrev reason2537 (bentHead : Bool) : String := if bentHead then "bowed heads" else "few righteous"

theorem textualCase  :
    ((words.drop 0).take 10 = ["מפני", "מה", "נברא", "העולם", "הבא", "ביו\"ד", "מפני", "שצדיקים", "שבו", "מועטים"]) ∧
    (reason2537 false = "few righteous") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 9 = ["ומפני", "מה", "כפוף", "ראשו", "מפני", "שצדיקים", "שבו", "כפוף", "ראשיהם"]) ∧
    (reason2537 true = "bowed heads") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WorldToComeWithYod
