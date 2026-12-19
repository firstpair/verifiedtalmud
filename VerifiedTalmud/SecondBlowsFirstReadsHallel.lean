import VerifiedTalmud.Catalog
/-! 32b:18–19. The second blows; the first reads Hallel. The Gemara asks. -/
namespace Talmud.SecondBlowsFirstReadsHallel
open Catalog

def paragraph18 : List String := ["מתני׳", "העובר", "לפני", "התיבה", "ביו\"ט", "של", "ר\"ה", "השני", "מתקיע", "ובשעת", "ההלל", "הראשון", "מקרא", "את", "ההלל:"]
def paragraph19 : List String := ["גמ׳", "מאי", "שנא", "שני", "מתקיע", "משום", "(משלי", "יד,", "כח)", "דברוב", "עם", "הדרת", "מלך", "אי", "הכי", "הלל", "נמי", "נימא", "בשני", "משום", "דברוב", "עם", "הדרת", "מלך"]

def words : List String := paragraph18 ++ paragraph19
abbrev leaders3490 : Nat × Nat := (2, 1)

theorem textualCase  :
    ((words.drop 7).take 8 = ["השני", "מתקיע", "ובשעת", "ההלל", "הראשון", "מקרא", "את", "ההלל:"]) ∧
    (leaders3490 = (2, 1)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 5 = ["גמ׳", "מאי", "שנא", "שני", "מתקיע"]) ∧
    (leaders3490.1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SecondBlowsFirstReadsHallel
