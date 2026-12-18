import VerifiedTalmud.Catalog
/-! 70b:15. Count forbidden and total. All must die. -/
namespace Talmud.OneInTenThousand
open Catalog

def words : List String := ["מתני׳", "כל", "הזבחים", "שנתערבו", "בחטאות", "המתות", "או", "בשור", "הנסקל", "אפילו", "אחת", "בריבוא", "ימותו", "כולן", "נתערבו", "בשור", "שנעבדה", "בו", "עבירה", "או"]

abbrev allDie3047 (forbidden total : Nat) : Bool := forbidden ≥ 1 && total ≥ 1

theorem textualCase  :
    ((words.drop 1).take 8 = ["כל", "הזבחים", "שנתערבו", "בחטאות", "המתות", "או", "בשור", "הנסקל"]) ∧
    (allDie3047 1 10000 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 5 = ["אפילו", "אחת", "בריבוא", "ימותו", "כולן"]) ∧
    (allDie3047 1 10000 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneInTenThousand
