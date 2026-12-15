import VerifiedTalmud.Catalog
/-! 71b:4. Count the ordinary service garments and the expanded set for the High Priest. Check that no garment is counted twice. Preserve the order of the addition and check that the shared garments are exactly the initial segment. -/
namespace Talmud.TheAdditionalFourGarments
open Catalog

def words : List String := ["מתני׳", "כהן", "גדול", "משמש", "בשמונה", "כלים", "וההדיוט", "בארבעה", "בכתונת", "ומכנסים", "ומצנפת", "ואבנט", "מוסיף", "עליו", "כ\"ג", "חשן", "ואפוד", "ומעיל", "וציץ", "באלו", "נשאלין", "באורים", "ותומים", "ואין", "נשאלין", "אלא", "למלך", "ולאב", "ב\"ד", "ולמי", "שהציבור", "צריך", "בו"]

inductive Garment where | tunic | trousers | mitre | belt | breastplate | ephod | robe | frontlet deriving DecidableEq
abbrev common := [Garment.tunic,.trousers,.mitre,.belt]
abbrev high := common ++ [Garment.breastplate,.ephod,.robe,.frontlet]

theorem textualCase  :
    ((words.drop 1).take 7 = ["כהן", "גדול", "משמש", "בשמונה", "כלים", "וההדיוט", "בארבעה"] ∧
     (words.drop 8).take 4 = ["בכתונת", "ומכנסים", "ומצנפת", "ואבנט"]) ∧
    (common.length = 4 ∧ high.length = 8 ∧ high.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 7 = ["מוסיף", "עליו", "כ\"ג", "חשן", "ואפוד", "ומעיל", "וציץ"]) ∧
    (high.take 4 = common ∧ high.drop 4 = [.breastplate,.ephod,.robe,.frontlet]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheAdditionalFourGarments
