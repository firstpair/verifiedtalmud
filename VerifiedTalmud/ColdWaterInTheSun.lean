import VerifiedTalmud.Catalog
/-! 146b:11–13. The first flag marks placing it in the sun and the second burying it in hot ashes. The mishna permits the sun. One might have forbidden the sun lest one come to insulate in hot ashes; the mishna teaches no such decree, while the ashes themselves remain forbidden. -/
namespace Talmud.ColdWaterInTheSun
open Catalog

def paragraph11 : List String := ["מתני׳", "נותנין", "תבשיל", "לתוך", "הבור", "בשביל", "שיהא", "שמור", "ואת", "המים", "היפים", "ברעים", "בשביל", "שיצננו", "ואת", "הצונן", "בחמה", "בשביל", "שיחמו", "מי", "שנשרו", "כליו", "בדרך", "במים", "מהלך", "בהן", "ואינו", "חושש", "הגיע", "לחצר", "החיצונה", "שוטחן", "בחמה", "אבל", "לא", "כנגד", "העם:"]
def paragraph12 : List String := ["גמ׳", "פשיטא", "מהו", "דתימא", "ניגזר", "משום", "אשוויי", "גומות", "קא", "משמע", "לן:"]
def paragraph13 : List String := ["ואת", "המים", "היפים", "ברעים:", "פשיטא", "סיפא", "איצטריכא", "ליה", "ואת", "הצונן", "בחמה", "הא", "נמי", "פשיטא", "מהו", "דתימא", "ניגזור", "דילמא", "אתי", "לאטמוני", "ברמץ", "קמ\"ל:"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev allowedHeat (inSun inAshes : Bool) := inSun && !inAshes

theorem textualCase (b : Bool) :
    ((words.drop 14).take 5 = ["ואת", "הצונן", "בחמה", "בשביל", "שיחמו"]) ∧
    (allowedHeat true false = true ∧ allowedHeat false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (s : Bool) :
    ((words.drop 65).take 4 = ["דילמא", "אתי", "לאטמוני", "ברמץ"]) ∧
    (allowedHeat s true = false ∧ allowedHeat s false = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ColdWaterInTheSun
