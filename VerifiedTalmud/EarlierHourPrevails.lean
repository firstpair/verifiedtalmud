import VerifiedTalmud.Catalog
/-! 93b:11. Contracts are compared by hour of issue; even one hour earlier wins. They divide the hundred dinars equally; with four wives each takes twenty-five. -/
namespace Talmud.EarlierHourPrevails
open Catalog

def words : List String := ["היו", "יוצאות", "כולן", "ביום", "אחד", "כל", "הקודמת", "לחברתה", "אפילו", "שעה", "אחת", "זכתה", "וכך", "היו", "כותבין", "בירושלים", "שעות", "היו", "כולן", "יוצאות", "בשעה", "אחת", "ואין", "שם", "אלא", "מנה", "חולקות", "בשוה:"]

abbrev prior2427 (hourA hourB : Nat) : Bool := hourA < hourB
abbrev share2427 (fund wives : Nat) : Nat := fund / wives

theorem textualCase  :
    ((words.drop 5).take 7 = ["כל", "הקודמת", "לחברתה", "אפילו", "שעה", "אחת", "זכתה"]) ∧
    (prior2427 3 4 = true ∧ prior2427 4 4 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 11 = ["היו", "כולן", "יוצאות", "בשעה", "אחת", "ואין", "שם", "אלא", "מנה", "חולקות", "בשוה:"]) ∧
    (share2427 100 4 = 25) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EarlierHourPrevails
