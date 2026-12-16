import VerifiedTalmud.Catalog
/-! 65b:13. The opening view adds the yield to finds and earnings. The inherited capital itself is excluded from the sum. Both humiliation and depreciation are assigned to her. The combined allocation accounts for all five amounts. -/
namespace Talmud.TheWifesEarningsAndTheFruitsOfInheritance
open Catalog

def words : List String := ["מתני׳", "מציאת", "האשה", "ומעשה", "ידיה", "לבעלה", "וירושתה", "הוא", "אוכל", "פירות", "בחייה", "בושתה", "ופגמה", "שלה"]

abbrev receipts350 (find earnings fruits : Nat) := find + earnings + fruits
abbrev compensation350 (shame depreciation : Nat) := shame + depreciation

theorem textualCase (f e y : Nat) :
    ((words.drop 1).take 10 = ["מציאת", "האשה", "ומעשה", "ידיה", "לבעלה", "וירושתה", "הוא", "אוכל", "פירות", "בחייה"]) ∧
    (receipts350 f e y - receipts350 f e 0 = y) := by
  refine ⟨by decide, ?_⟩
  unfold receipts350
  omega

theorem consequence (f e y h d : Nat) :
    ((words.drop 11).take 3 = ["בושתה", "ופגמה", "שלה"]) ∧
    (receipts350 f e y + compensation350 h d = f + e + y + h + d) := by
  refine ⟨by decide, ?_⟩
  unfold receipts350 compensation350
  omega

end Talmud.TheWifesEarningsAndTheFruitsOfInheritance
