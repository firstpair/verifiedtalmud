import VerifiedTalmud.Catalog
/-! 46a:16–17. A yoke disqualifies whether or not work is done with it; other labors disqualify only while working. Flags: a yoke; during work. Read as a generalization and a detail, only the yoke would disqualify. The Gemara rejects this, since “that” (asher) is an inclusion. Flags: a yoke, and reading the verse by that rule. -/
namespace Talmud.YokeAndOtherLabors
open Catalog

def paragraph16 : List String := ["דתניא", "עול", "אין", "לי", "אלא", "עול", "שאר", "עבודות", "מנין", "ת\"ל", "(במדבר", "יט,", "ב)", "אשר", "לא", "עלה", "עליה", "עול", "מכל", "מקום", "אם", "כן", "מה", "ת\"ל", "עול", "עול", "פוסל", "בין", "בשעת", "עבודה", "בין", "שלא", "בשעת", "עבודה", "שאר", "עבודות", "אין", "פוסלות", "אלא", "בשעת", "עבודה"]
def paragraph17 : List String := ["ואימא", "אשר", "לא", "עלה", "עליה", "כלל", "עול", "פרט", "כלל", "ופרט", "אין", "בכלל", "אלא", "מה", "שבפרט", "עול", "אין", "מידי", "אחרינא", "לא", "אשר", "רבויא", "הוא"]

def words : List String := paragraph16 ++ paragraph17
abbrev disqualifies (isYoke duringWork : Bool) : Bool := isYoke || duringWork
abbrev byGeneralDetail (isYoke generalDetail : Bool) : Bool := if generalDetail then isYoke else true

theorem textualCase  :
    ((words.drop 25).take 9 = ["עול", "פוסל", "בין", "בשעת", "עבודה", "בין", "שלא", "בשעת", "עבודה"]) ∧
    (disqualifies true false = true ∧ disqualifies false false = false ∧ disqualifies false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 49).take 7 = ["כלל", "ופרט", "אין", "בכלל", "אלא", "מה", "שבפרט"]) ∧
    (byGeneralDetail false true = false ∧ byGeneralDetail false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YokeAndOtherLabors
