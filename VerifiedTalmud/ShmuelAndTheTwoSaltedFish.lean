import VerifiedTalmud.Catalog
/-! 113a:1–4. Take the proposed broad reading to include the case of both fish being salted. The narrower explanation restricts the example to one salted fish. Check only the scope of the quoted permission. The intersection of the two readings leaves one salt pattern. Such a case cannot resolve how broadly to read the first clause. -/
namespace Talmud.ShmuelAndTheTwoSaltedFish
open Catalog

def paragraph1 : List String := ["ולימא", "ליה", "מדשמואל", "דאמר", "שמואל", "מליח", "הרי", "הוא", "כרותח", "וכבוש", "הרי", "הוא", "כמבושל"]
def paragraph2 : List String := ["אי", "מדשמואל", "הוה", "אמינא", "הני", "מילי", "דמן", "אבל", "צירן", "ורוטבן", "לא", "קמשמע", "לן"]
def paragraph3 : List String := ["מיתיבי", "דג", "טהור", "שמלחו", "עם", "דג", "טמא", "מותר", "מאי", "לאו", "שהיו", "שניהן", "מלוחין", "לא", "כגון", "שהיה", "טהור", "מליח", "וטמא", "תפל"]
def paragraph4 : List String := ["והא", "מדקתני", "סיפא", "(אבל", "אם", "היה", "טהור", "מליח", "וטמא", "תפל)", "מכלל", "דרישא", "בששניהם", "מלוחין", "עסקינן", "פרושי", "קא", "מפרש", "טהור", "שמלחו", "עם", "דג", "טמא", "מותר", "כיצד", "שהיה", "טהור", "מליח", "וטמא", "תפל"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
def fits (broad permittedSalted otherSalted : Bool) := permittedSalted && (broad || !otherSalted)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  false

theorem textualCase (p t : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 27).take 7 = ["דג", "טהור", "שמלחו", "עם", "דג", "טמא", "מותר"] ∧
     (words.drop 34).take 5 = ["מאי", "לאו", "שהיו", "שניהן", "מלוחין"] ∧
     (words.drop 42).take 4 = ["טהור", "מליח", "וטמא", "תפל"]) ∧
    (fits true p t ≠ fits false p t ↔ p = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> decide

theorem consequence (p t : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 61).take 3 = ["פרושי", "קא", "מפרש"] ∧
     (words.drop 70).take 6 = ["כיצד", "שהיה", "טהור", "מליח", "וטמא", "תפל"]) ∧
    ((fits true p t = true ∧ fits false p t = true) ↔ p = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> decide

end Talmud.ShmuelAndTheTwoSaltedFish
