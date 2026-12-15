import VerifiedTalmud.Catalog
/-! 13b:2–4. The first flag marks intent formed while sprinkling, the second intent about pouring the remainder. He asks whether such intent never disqualifies. When formed while sprinkling: “I sprinkle in order to pour the remainder tomorrow”. -/
namespace Talmud.IntentForTheRemainderAndPortions
open Catalog

def paragraph2 : List String := ["א\"ל", "ההוא", "מרבנן", "לרבא", "ושפיכת", "שירים", "והקטרת", "אימורין", "לא", "פסלה", "בהו", "מחשבה"]
def paragraph3 : List String := ["והתנן", "יכול", "לא", "תהא", "מחשבה", "מועלת", "אלא", "באכילת", "בשר", "מנין", "לרבות", "שפיכת", "שירים", "והקטרת", "אימורים", "ת\"ל", "(ויקרא", "ז,", "יח)", "ואם", "האכל", "יאכל", "בשתי", "אכילות", "הכתוב", "מדבר", "אחת", "אכילת", "אדם", "ואחת", "אכילת", "מזבח"]
def paragraph4 : List String := ["לא", "קשיא", "הא", "דאמר", "הריני", "זורק", "על", "מנת", "לשפוך", "שירים", "למחר", "הא", "דאמר", "הריני", "שופך", "שירים", "על", "מנת", "להקטיר", "אימורין", "למחר:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev piggulByIntent (onSprinkling aboutRemainder : Bool) : Bool := onSprinkling || !aboutRemainder

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 1 = ["לרבא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 4).take 8 = ["ושפיכת", "שירים", "והקטרת", "אימורין", "לא", "פסלה", "בהו", "מחשבה"]) ∧
    (piggulByIntent false true = false ∧ piggulByIntent true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 46).take 9 = ["הא", "דאמר", "הריני", "זורק", "על", "מנת", "לשפוך", "שירים", "למחר"]) ∧
    (piggulByIntent true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.IntentForTheRemainderAndPortions
