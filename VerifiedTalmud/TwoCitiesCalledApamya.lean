import VerifiedTalmud.Catalog
/-! 71b:14. An upper and a lower one, a parasang apart. Rav Shmuel, who sets the border there, is left unnamed: the catalog has several Sages of that name. One fit and one unfit, so the unfit one is the other. -/
namespace Talmud.TwoCitiesCalledApamya
open Catalog

def words : List String := ["לתחתית", "בדיגלת", "עד", "היכא", "אמר", "רב", "שמואל", "עד", "אפמייא", "תתאה", "תרתי", "אפמייא", "הויין", "חדא", "עיליתא", "וחדא", "תתייתא", "חדא", "כשירה", "וחדא", "פסולה", "ובין", "חדא", "לחדא", "פרסה", "וקא", "קפדי", "אהדדי", "ואפילו", "נורא", "לא", "מושלי", "אהדדי", "וסימניך", "דפסולתא", "הא", "דמישתעיא", "מישנית"]

abbrev apamyas : Nat := 2
abbrev fitApamyas : Nat := 1

theorem textualCase (a : Nat) :
    ((words.drop 10).take 3 = ["תרתי", "אפמייא", "הויין"]) ∧
    (a = apamyas → a = 2) := by
  refine ⟨by decide, ?_⟩
  unfold apamyas
  omega

theorem consequence (u : Nat) :
    ((words.drop 17).take 4 = ["חדא", "כשירה", "וחדא", "פסולה"]) ∧
    (u = apamyas - fitApamyas → u = 1) := by
  refine ⟨by decide, ?_⟩
  unfold apamyas fitApamyas
  omega

end Talmud.TwoCitiesCalledApamya
