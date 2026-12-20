import VerifiedTalmud.Catalog
/-! 43a:6, 43a:7. Read the three repeated items against the preceding mishna. For the handful itself the absence of a separate permitting act blocks this liability independently of whether the handful has been put on the altar. Restrict to items that already ascended. While still there they remain. For an item that has descended, the reply adds return if the fire took hold. -/
namespace Talmud.ReturnAfterTheFireTakesHold
open Catalog

def paragraph6 : List String := ["מאי", "קא", "משמע", "לן", "אי", "דאין", "חייבין", "עליו", "משום", "פיגול", "תנינא", "אלו", "דברים", "שאין", "חייבין", "עליהם", "משום", "פיגול", "הקומץ", "והקטרת", "והלבונה", "ומנחת", "כהנים", "ומנחת", "כהן", "משיח", "ומנחת", "נסכים", "והדם"]
def paragraph7 : List String := ["אלא", "דאם", "עלו", "לא", "ירדו", "תנינא", "הלן", "והיוצא", "והטמא", "ושנשחט", "חוץ", "לזמנו", "וחוץ", "למקומו", "אם", "עלו", "לא", "ירדו"]
def context43ap5 : List String := ["גמ׳", "אמר", "עולא", "קומץ", "פיגול", "שהעלו", "על", "גבי", "המזבח", "פקע", "פיגולו", "ממנו", "אם", "אחרים", "מביא", "לידי", "פיגול", "הוא", "עצמו", "לא", "כל", "שכן", "מאי", "קאמר", "הכי", "קאמר", "אם", "אינו", "מתקבל", "היאך", "מביא", "אחרים", "לידי", "פיגול"]
def context43ap8 : List String := ["ואלא", "דאם", "ירדו", "יעלו", "הא", "נמי", "תנינא", "כשם", "שאם", "עלו", "לא", "ירדו", "כך", "אם", "ירדו", "לא", "יעלו", "לא", "צריכא", "שמשלה", "בהן", "האור"]
def words : List String := paragraph6 ++ paragraph7

def staysOrReturns (stillUp burned : Bool) := stillUp || burned

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((context43ap5.drop 1).take 2 = ["אמר", "עולא"]) else
  false

theorem previousExclusion :
    (inPassage «ulla» = true ∧
     (context43ap5.drop 9).take 3 = ["פקע", "פיגולו", "ממנו"] ∧
     (words.drop 4).take 6 = ["אי", "דאין", "חייבין", "עליו", "משום", "פיגול"] ∧
     (words.drop 18).take 3 = ["הקומץ", "והקטרת", "והלבונה"]) ∧
    (∀ doneAct : Bool, (false && doneAct) = false ∧ (true && doneAct) = doneAct) := by
  refine ⟨by decide, ?_⟩
  intro b
  cases b <;> decide

theorem returnAfterDescent (up fire : Bool) :
    (inPassage «ulla» = true ∧
     (context43ap8.drop 8).take 9 = ["שאם", "עלו", "לא", "ירדו", "כך", "אם", "ירדו", "לא", "יעלו"] ∧
     (context43ap8.drop 17).take 5 = ["לא", "צריכא", "שמשלה", "בהן", "האור"] ∧
     (words.drop 30).take 4 = ["דאם", "עלו", "לא", "ירדו"] ∧
     (words.drop 43).take 4 = ["אם", "עלו", "לא", "ירדו"]) ∧
    (staysOrReturns up fire ≠ up ↔ up = false ∧ fire = true) := by
  refine ⟨by decide, ?_⟩
  cases up <;> cases fire <;> decide

end Talmud.ReturnAfterTheFireTakesHold
