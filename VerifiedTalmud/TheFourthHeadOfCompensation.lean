import VerifiedTalmud.Catalog
/-! 39a:7. Compare the two compensation schedules with the three shared assessments fixed. The difference is exactly the additional assessment for pain, even if one of the common assessments is zero. Keep the first two amounts fixed but let the third vary. Equality of totals requires the three-part schedule’s third component to cover both the fourth component and the other third component. The equation abstracts from the separate timing issue. -/
namespace Talmud.TheFourthHeadOfCompensation
open Catalog

def words : List String := ["מתני׳", "המפתה", "נותן", "שלשה", "דברים", "והאונס", "ארבעה", "המפתה", "נותן", "בושת", "ופגם", "וקנס", "מוסיף", "עליו", "אונס", "שנותן", "את", "הצער", "מה", "בין", "אונס", "למפתה", "האונס", "נותן", "את", "הצער", "והמפתה", "אינו", "נותן", "את", "הצער", "האונס", "נותן", "מיד", "והמפתה", "לכשיוציא", "האונס", "שותה", "בעציצו", "והמפתה", "אם", "רצה", "להוציא", "מוציא"]

def total (shame loss fine pain : Nat) := shame+loss+fine+pain

theorem textualCase (a b c d : Nat) :
    ((words.drop 1).take 6 = ["המפתה", "נותן", "שלשה", "דברים", "והאונס", "ארבעה"] ∧
     (words.drop 7).take 5 = ["המפתה", "נותן", "בושת", "ופגם", "וקנס"] ∧
     (words.drop 12).take 6 = ["מוסיף", "עליו", "אונס", "שנותן", "את", "הצער"]) ∧
    (total a b c d - total a b c 0 = d) := by
  refine ⟨by decide, ?_⟩
  unfold total
  omega

theorem consequence (a b c d e : Nat) :
    ((words.drop 22).take 9 = ["האונס", "נותן", "את", "הצער", "והמפתה", "אינו", "נותן", "את", "הצער"] ∧
     (words.drop 31).take 3 = ["האונס", "נותן", "מיד"]) ∧
    (total a b c d = total a b e 0 ↔ e = c+d) := by
  refine ⟨by decide, ?_⟩
  unfold total
  omega

end Talmud.TheFourthHeadOfCompensation
