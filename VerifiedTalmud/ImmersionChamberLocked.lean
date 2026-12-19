import VerifiedTalmud.Catalog
/-! 26a:1–4. Occupied. Immersed. -/
namespace Talmud.ImmersionChamberLocked
open Catalog

def paragraph1 : List String := ["במסיבה", "ההולכת", "לו", "תחת", "הבירה", "ונרות", "דולקין", "מכאן", "ומכאן", "עד", "שהוא", "מגיע", "לבית", "הטבילה", "ומדורה", "היתה", "שם", "ובית", "הכסא", "של", "כבוד", "זה", "היה", "כבודו", "מצאו", "נעול", "יודע", "שיש", "שם", "אדם", "פתוח", "בידוע", "שאין", "שם", "אדם"]
def paragraph2 : List String := ["ירד", "וטבל", "עלה", "ונסתפג", "ונתחמם", "כנגד", "המדורה", "בא", "וישב", "לו", "אצל", "אחיו", "הכהנים", "עד", "שהיו", "שערים", "נפתחים", "יוצא", "והולך", "לו"]
def paragraph3 : List String := ["מי", "שהוא", "רוצה", "לתרום", "את", "המזבח", "משכים", "וטובל", "עד", "שלא", "יבא", "הממונה", "וכי", "באיזה", "שעה", "בא", "הממונה", "לא", "כל", "העתים", "שוות", "פעמים", "שהוא", "בא", "מקרות", "הגבר", "או", "סמוך", "לו", "מלפניו", "או", "מאחריו"]
def paragraph4 : List String := ["הממונה", "בא", "ודפק", "עליהן", "והן", "פתחו", "לו", "אמר", "להן", "מי", "שטבל", "יבא", "ויפיס", "הפיסו", "מי", "שזכה", "זכה", "בו:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev occupied5566 : Bool := true

theorem textualCase  :
    ((words.drop 24).take 6 = ["מצאו", "נעול", "יודע", "שיש", "שם", "אדם"]) ∧
    (occupied5566 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 35).take 4 = ["ירד", "וטבל", "עלה", "ונסתפג"]) ∧
    (occupied5566 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImmersionChamberLocked
