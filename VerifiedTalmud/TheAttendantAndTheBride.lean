import VerifiedTalmud.Catalog
/-! 86a:14. A Boolean identifies each of the two groups sharing one house and a central boiler. Service does not change membership. Away from his group the attendant must refrain from eating. The bride remains with her own group even as she turns her face. The model concerns eating with one’s registered group. -/
namespace Talmud.TheAttendantAndTheBride
open Catalog

def words : List String := ["מתני׳", "שתי", "חבורות", "שהיו", "אוכלין", "בבית", "אחד", "אלו", "הופכין", "את", "פניהם", "הילך", "ואוכלין", "ואלו", "הופכין", "את", "פניהם", "הילך", "ואוכלין", "והמיחם", "באמצע", "כשהשמש", "עומד", "למזוג", "קופץ", "את", "פיו", "ומחזיר", "את", "פניו", "עד", "שמגיע", "אצל", "חבורתו", "ואוכל", "והכלה", "הופכת", "את", "פניה", "ואוכלת:"]

abbrev mayEat787 (member here _turned : Bool) := member == here

theorem textualCase (m t : Bool) :
    ((words.drop 1).take 6 = ["שתי", "חבורות", "שהיו", "אוכלין", "בבית", "אחד"] ∧
     (words.drop 21).take 14 = ["כשהשמש", "עומד", "למזוג", "קופץ", "את", "פיו", "ומחזיר", "את", "פניו", "עד", "שמגיע", "אצל", "חבורתו", "ואוכל"]) ∧
    (mayEat787 m (!m) t = false ∧ mayEat787 m m t = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases t <;> decide

theorem consequence (m : Bool) :
    ((words.drop 35).take 5 = ["והכלה", "הופכת", "את", "פניה", "ואוכלת:"]) ∧
    (mayEat787 m m true = mayEat787 m m false ∧ mayEat787 m m true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TheAttendantAndTheBride
