import VerifiedTalmud.Catalog
/-! 32a:16. Damage. Both exempt. -/
namespace Talmud.BothRunningExempt
open Catalog

def words : List String := ["מתני׳", "שנים", "שהיו", "מהלכין", "ברה\"ר", "אחד", "רץ", "ואחד", "מהלך", "או", "שהיו", "שניהם", "רצין", "והזיקו", "זה", "את", "זה", "שניהם", "פטורין:"]

abbrev exempt5406 : Bool := true

theorem textualCase  :
    ((words.drop 9).take 4 = ["או", "שהיו", "שניהם", "רצין"]) ∧
    (exempt5406 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 6 = ["והזיקו", "זה", "את", "זה", "שניהם", "פטורין:"]) ∧
    (exempt5406 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BothRunningExempt
