import VerifiedTalmud.Catalog
/-! 48b:10. Track women in fixed order once all three are working. The first returns to kneading while the second takes the oven. The first two shifts change the assignment and the third restores it. The assurance about leavening presupposes uninterrupted work. -/
namespace Talmud.TheThreeBakersRotate
open Catalog

def words : List String := ["גמ׳", "ת\"ר", "לשה", "היא", "מקטפת", "וחבירתה", "לשה", "תחתיה", "מקטפת", "היא", "אופה", "וחבירתה", "מקטפת", "תחתיה", "והשלישית", "לשה", "אופה", "היא", "לשה", "וחבירתה", "אופה", "תחתיה", "והשלישית", "מקטפת", "וחוזרת", "חלילה", "כל", "זמן", "שעוסקות", "בבצק", "אינו", "בא", "לידי", "חימוץ:"]

abbrev shift201 (x : String × String × String) := (x.2.2, x.1, x.2.1)
abbrev full201 := ("אופה","מקטפת","לשה")

theorem textualCase  :
    ((words.drop 8).take 8 = ["מקטפת", "היא", "אופה", "וחבירתה", "מקטפת", "תחתיה", "והשלישית", "לשה"] ∧
     (words.drop 16).take 8 = ["אופה", "היא", "לשה", "וחבירתה", "אופה", "תחתיה", "והשלישית", "מקטפת"]) ∧
    (shift201 full201 = ("לשה","אופה","מקטפת")) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 2 = ["וחוזרת", "חלילה"] ∧
     (words.drop 26).take 8 = ["כל", "זמן", "שעוסקות", "בבצק", "אינו", "בא", "לידי", "חימוץ:"]) ∧
    (shift201 full201 ≠ full201 ∧ shift201 (shift201 full201) ≠ full201 ∧ shift201 (shift201 (shift201 full201)) = full201) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheThreeBakersRotate
