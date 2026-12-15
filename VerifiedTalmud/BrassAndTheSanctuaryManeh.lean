import VerifiedTalmud.Catalog
/-! 5a:16–18. Use twenty-five shekels per ordinary maneh and sixty maneh per talent. Compare the two candidate scales by counting full talents including the remainder. -/
namespace Talmud.BrassAndTheSanctuaryManeh
open Catalog

def paragraph16 : List String := ["אלא", "מדלא", "מנאן", "הכתוב", "אלא", "בפרוטרוט", "ש\"מ", "מנה", "של", "קודש", "כפול", "היה"]
def paragraph17 : List String := ["ודילמא", "כללי", "קחשיב", "בככרי", "פרטי", "לא", "קא", "חשיב", "בככרי"]
def paragraph18 : List String := ["אלא", "מהכא", "(שמות", "לח,", "כט)", "ונחושת", "התנופה", "שבעים", "ככר", "ואלפים", "וארבע", "מאות", "שקל", "שהרי", "כאן", "תשעים", "וששה", "מנה", "ולא", "מנאן", "הכתוב", "אלא", "בפרוטרוט", "שמע", "מינה", "מנה", "של", "קודש", "כפול", "היה"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev ordinaryTalent := 60 * 25
abbrev sacredTalent := 60 * (2 * 25)

theorem textualCase  :
    ((words.drop 30).take 9 = ["ואלפים", "וארבע", "מאות", "שקל", "שהרי", "כאן", "תשעים", "וששה", "מנה"]) ∧
    (2400 = 96 * 25 ∧ 2400 = ordinaryTalent + 36 * 25 ∧ 36 * 25 < ordinaryTalent) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 6 = ["שבעים", "ככר", "ואלפים", "וארבע", "מאות", "שקל"] ∧
     (words.drop 44).take 7 = ["שמע", "מינה", "מנה", "של", "קודש", "כפול", "היה"]) ∧
    ((70 * sacredTalent + 2400) / sacredTalent = 70 ∧ (70 * ordinaryTalent + 2400) / ordinaryTalent = 71) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BrassAndTheSanctuaryManeh
