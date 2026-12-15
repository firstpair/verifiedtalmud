import VerifiedTalmud.Catalog
/-! 18b:9–10. The first flag says he sowed as he heard the spirits advise, the second that the world’s crops were struck. Acting on what he heard, his crop was spared while everyone else’s was struck. The first flag says the pious man overheard them, the second that what he heard reached the dead. The spirit knew that their words had been heard among the living, so the dead know; the next paragraph objects that another who died may have told them. -/
namespace Talmud.DeadWhoKnewFromTheLiving
open Catalog

def paragraph9 : List String := ["אמרה", "לו", "אשתו", "מפני", "מה", "אשתקד", "של", "כל", "העולם", "כולו", "לקה", "ושלך", "לא", "לקה", "ועכשיו", "של", "כל", "העולם", "כולו", "נשדף", "ושלך", "לא", "נשדף", "סח", "לה", "כל", "הדברים", "הללו", "אמרו", "לא", "היו", "ימים", "מועטים", "עד", "שנפלה", "קטטה", "בין", "אשתו", "של", "אותו", "חסיד", "ובין", "אמה", "של", "אותה", "ריבה", "אמרה", "לה", "לכי", "ואראך", "בתך", "שהיא", "קבורה", "במחצלת", "של", "קנים"]
def paragraph10 : List String := ["לשנה", "האחרת", "הלך", "ולן", "בבית", "הקברות", "ושמע", "אותן", "רוחות", "שמספרות", "זו", "עם", "זו", "אמרה", "לה", "חברתי", "בואי", "ונשוט", "בעולם", "ונשמע", "מאחורי", "הפרגוד", "מה", "פורענות", "בא", "לעולם", "אמרה", "לה", "חברתי", "הניחני", "דברים", "שביני", "לבינך", "כבר", "נשמעו", "בין", "החיים", "אלמא", "ידעי"]

def words : List String := paragraph9 ++ paragraph10
abbrev cropsSaved (followedSpirits worldStricken : Bool) : Bool := followedSpirits || !worldStricken
abbrev deadKnow (overheard reported : Bool) : Bool := overheard && reported

theorem textualCase (w : Bool) :
    ((words.drop 6).take 8 = ["של", "כל", "העולם", "כולו", "לקה", "ושלך", "לא", "לקה"]) ∧
    (cropsSaved true w = true ∧ cropsSaved false true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (r : Bool) :
    ((words.drop 89).take 6 = ["כבר", "נשמעו", "בין", "החיים", "אלמא", "ידעי"]) ∧
    (deadKnow true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.DeadWhoKnewFromTheLiving
