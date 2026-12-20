import VerifiedTalmud.Catalog
/-! 50a:1, 50a:2, 50a:3. Scale the five and six examples in the baraita supporting Shmuel. The same one-unit difference belongs to the buyer in the overpriced direction and to the seller in the underpriced direction. For a positive shortfall below one sixth, compare immediate waiver with a period for consulting a merchant or relative. Test a demand inside or outside that proposed period. Under the proposed delayed-waiver reading a timely smaller discrepancy allows recovery of the difference. The additional option of unwinding the transaction distinguishes an exact sixth. -/
namespace Talmud.SixForFiveAndTheReviewPeriod
open Catalog

def paragraph1 : List String := ["שוה", "שש", "בחמש", "מי", "נתאנה", "מוכר", "יד", "מוכר", "על", "העליונה", "רצה", "אומר", "לו", "תן", "לי", "מקחי", "או", "תן", "לי", "מה", "שאוניתני"]
def paragraph2 : List String := ["איבעיא", "להו", "פחות", "משתות", "לרבנן", "לאלתר", "הויא", "מחילה", "או", "בכדי", "שיראה", "לתגר", "או", "לקרובו", "ואם", "תמצי", "לומר", "בכדי", "שיראה", "לתגר", "או", "לקרובו", "מאי", "איכא", "בין", "שתות", "לפחות", "משתות"]
def paragraph3 : List String := ["איכא", "דאילו", "שתות", "ידו", "על", "העליונה", "רצה", "חוזר", "רצה", "קונה", "ומחזיר", "אונאה", "ואילו", "פחות", "משתות", "קנה", "ומחזיר", "אונאה"]
def context49bp14 : List String := ["תניא", "כוותיה", "דשמואל", "מי", "שהוטל", "עליו", "ידו", "על", "העליונה", "כיצד", "מכר", "לו", "שוה", "ה'", "בו'", "מי", "נתאנה", "לוקח", "יד", "לוקח", "על", "העליונה", "רצה", "אומר", "תן", "לי", "מעותי", "או", "תן", "לי", "מה", "שאוניתני", "מכר", "לו"]
def context50ap4 : List String := ["מאי", "תא", "שמע", "חזרו", "לדברי", "חכמים"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3

def lostBySeller (value price : Nat) := value - price
def recovered (immediate inTime : Bool) (difference : Nat) :=
  if !immediate && inTime then difference else 0
def rescind (sixth timely : Bool) := sixth && timely

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context49bp14.drop 2).take 1 = ["דשמואל"]) else
  false

theorem roles (unit : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (context49bp14.drop 15).take 3 = ["מי", "נתאנה", "לוקח"] ∧
     (words.drop 0).take 10 = ["שוה", "שש", "בחמש", "מי", "נתאנה", "מוכר", "יד", "מוכר", "על", "העליונה"]) ∧
    (0 < unit → lostBySeller (6*unit) (5*unit) = unit ∧ lostBySeller (5*unit) (6*unit) = 0 ∧ 5*unit + unit = 6*unit) := by
  refine ⟨by decide, ?_⟩
  unfold lostBySeller
  omega

theorem waiver (gap : Nat) (timely : Bool) :
    ((context50ap4.drop 1).take 2 = ["תא", "שמע"] ∧
     (words.drop 23).take 12 = ["פחות", "משתות", "לרבנן", "לאלתר", "הויא", "מחילה", "או", "בכדי", "שיראה", "לתגר", "או", "לקרובו"]) ∧
    (0 < gap → (recovered true timely gap ≠ recovered false timely gap ↔ timely = true)) := by
  refine ⟨by decide, ?_⟩
  cases timely <;> simp [recovered] <;> omega

theorem option (timely : Bool) :
    ((words.drop 50).take 5 = ["דאילו", "שתות", "ידו", "על", "העליונה"] ∧
     (words.drop 61).take 6 = ["ואילו", "פחות", "משתות", "קנה", "ומחזיר", "אונאה"]) ∧
    (rescind true timely ≠ rescind false timely ↔ timely = true) := by
  refine ⟨by decide, ?_⟩
  cases timely <;> decide

end Talmud.SixForFiveAndTheReviewPeriod
