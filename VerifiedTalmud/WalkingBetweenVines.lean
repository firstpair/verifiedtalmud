import VerifiedTalmud.Catalog
/-! 91b:14, 91b:18, 91b:19. Assume the family can bring grapes without interrupting the worker. With an interruption the ban on wasted time would already block fetching even if a different vine were permitted. In these two arguments the absence of an independent Torah entitlement while walking excludes only the conjunction of travel counting as labor and the cross-vine entitlement. The first response denies that walking is work. The second permits that premise and denies the other-vine rule. Each produces the same absence of an independent right despite opposite answers about vines. -/
namespace Talmud.WalkingBetweenVines
open Catalog

def paragraph14 : List String := ["תא", "שמע", "אבל", "מונע", "את", "עצמו", "עד", "שמגיע", "למקום", "היפות", "ואוכל", "ואי", "אמרת", "עושה", "בגפן", "זה", "אוכל", "בגפן", "אחר", "ניזיל", "וניתי", "וניכול", "התם", "משום", "ביטול", "מלאכה", "לא", "קא", "מיבעיא", "לן", "כי", "קא", "מבעיא", "לן", "היכא", "דאיכא", "אשתו", "ובניו", "מאי"]
def paragraph18 : List String := ["איכא", "דאמרי", "סברוה", "מהלך", "לאו", "כעושה", "מעשה", "דמי", "והיינו", "טעמא", "דמדאורייתא", "לא", "אכיל", "משום", "דלאו", "כעושה", "מעשה", "דמי", "הא", "עושה", "מעשה", "אכיל", "מדאורייתא", "אלמא", "עושה", "בגפן", "זה", "אוכל", "בגפן", "אחר"]
def paragraph19 : List String := ["לא", "לעולם", "אימא", "לך", "עושה", "בגפן", "זה", "אינו", "אוכל", "בגפן", "אחר"]
def context91bp15 : List String := ["תא", "שמע", "וכולם", "לא", "אמרו", "אלא", "בשעת", "מלאכה", "אבל", "מפני", "השב", "אבידה", "לבעלים", "אמרו", "פועלים", "אוכלים", "בהליכתן", "מאומן", "לאומן", "ובחזירתן", "מן", "הגת"]
def context91bp16 : List String := ["סברוה", "מהלך", "כעושה", "מעשה", "דמי", "ומשום", "השב", "אבידה", "לבעלים", "הוא", "דאכיל", "מדאורייתא", "לא", "אכיל", "אלמא", "עושה", "בגפן", "זה", "אינו", "אוכל", "בגפן", "אחר"]
def context91bp17 : List String := ["לא", "לעולם", "אימא", "לך", "עושה", "בגפן", "זה", "אוכל", "בגפן", "אחר", "ומהלך", "לאו", "כעושה", "מעשה", "דמי"]
def context92ap1 : List String := ["ומהלך", "כעושה", "מעשה", "דמי:"]
def words : List String := paragraph14 ++ paragraph18 ++ paragraph19

def canFetch (another workLost : Bool) := another && !workLost
def fromLaw (walkCounts crossVine : Bool) := walkCounts && crossVine

theorem interruption (loss : Bool) :
    ((words.drop 22).take 8 = ["התם", "משום", "ביטול", "מלאכה", "לא", "קא", "מיבעיא", "לן"] ∧
     (words.drop 34).take 5 = ["היכא", "דאיכא", "אשתו", "ובניו", "מאי"]) ∧
    (canFetch true loss ≠ canFetch false loss ↔ loss = false) := by
  refine ⟨by decide, ?_⟩
  cases loss <;> decide

theorem readings (walking other : Bool) :
    ((context91bp15.drop 16).take 3 = ["בהליכתן", "מאומן", "לאומן"] ∧
     (context91bp16.drop 0).take 5 = ["סברוה", "מהלך", "כעושה", "מעשה", "דמי"] ∧
     (context91bp17.drop 10).take 5 = ["ומהלך", "לאו", "כעושה", "מעשה", "דמי"] ∧
     (words.drop 42).take 5 = ["מהלך", "לאו", "כעושה", "מעשה", "דמי"] ∧
     (words.drop 57).take 5 = ["הא", "עושה", "מעשה", "אכיל", "מדאורייתא"]) ∧
    (fromLaw walking other = false ↔ walking = false ∨ other = false) := by
  refine ⟨by decide, ?_⟩
  cases walking <;> cases other <;> decide

theorem countermodels :
    ((context92ap1.drop 0).take 4 = ["ומהלך", "כעושה", "מעשה", "דמי:"] ∧
     (words.drop 70).take 10 = ["לעולם", "אימא", "לך", "עושה", "בגפן", "זה", "אינו", "אוכל", "בגפן", "אחר"]) ∧
    (fromLaw false true = fromLaw true false ∧ fromLaw true false = false ∧ fromLaw true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WalkingBetweenVines
