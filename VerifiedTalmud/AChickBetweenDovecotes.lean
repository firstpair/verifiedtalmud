import VerifiedTalmud.Catalog
/-! 23b:5, 23b:8. The reply removes a competing larger source. In the following explanation use the fifty-cubit limit reported by Ukva bar Ḥama for a chick that walks. Fix equal populations. The continuation restricts outside access by the vineyard path. Under these assumptions exactly one cote is nearer unless the distances coincide. -/
namespace Talmud.AChickBetweenDovecotes
open Catalog

def paragraph5 : List String := ["תנן", "ניפול", "הנמצא", "בתוך", "חמשים", "אמה", "הרי", "הוא", "של", "בעל", "השובך", "ואף", "על", "גב", "דאיכא", "אחרינא", "דנפיש", "מיניה", "בדליכא"]
def paragraph8 : List String := ["תא", "שמע", "נמצא", "בין", "שני", "שובכות", "קרוב", "לזה", "שלו", "וקרוב", "לזה", "שלו", "ואף", "על", "גב", "דחד", "מינייהו", "נפיש", "מחבריה", "הכא", "במאי", "עסקינן", "ששניהן", "שוין", "וליזיל", "בתר", "רובא", "דעלמא", "הכא", "במאי", "עסקינן"]
def context23bp2 : List String := ["גמ׳", "אמר", "רבי", "חנינא", "רוב", "וקרוב", "הולכין", "אחר", "הרוב", "ואע\"ג", "דרובא", "דאורייתא", "וקורבא", "דאורייתא", "אפילו", "הכי", "רובא", "עדיף"]
def context23bp6 : List String := ["אי", "הכי", "אימא", "סיפא", "חוץ", "מחמשים", "אמה", "הרי", "הוא", "של", "מוצאו", "ואי", "דליכא", "ודאי", "מההוא", "נפל", "הכא", "במאי", "עסקינן", "במדדה", "דאמר", "רב", "עוקבא", "בר", "חמא", "כל", "המדדה", "אין", "מדדה", "יותר", "מחמשים"]
def context24ap1 : List String := ["בשביל", "של", "כרמים", "דאם", "איתא", "דמעלמא", "אתי", "כיון", "דמידדי", "לא", "מצי", "אתי", "דכל", "דמידדי", "והדר", "חזי", "ליה", "לקיניה", "מידדי", "ואי", "לא", "לא", "מידדי"]
def words : List String := paragraph5 ++ paragraph8

def reachable (distance : Nat) := decide (distance ≤ 50)
def nearer (a b : Nat) := decide (a < b)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((context23bp2.drop 2).take 2 = ["רבי", "חנינא"]) else
  if p = «mar-ukva-b-chama» then decide ((context23bp6.drop 21).take 4 = ["רב", "עוקבא", "בר", "חמא"]) else
  false

theorem limit (d : Nat) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «mar-ukva-b-chama» = true ∧
     (words.drop 3).take 3 = ["בתוך", "חמשים", "אמה"] ∧
     (words.drop 11).take 8 = ["ואף", "על", "גב", "דאיכא", "אחרינא", "דנפיש", "מיניה", "בדליכא"]) ∧
    (reachable 50 = true ∧ (reachable d = false ↔ 50 < d)) := by
  refine ⟨by decide, ?_⟩
  simp [reachable] <;> omega

theorem equal (a b : Nat) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (context24ap1.drop 0).take 3 = ["בשביל", "של", "כרמים"] ∧
     (words.drop 25).take 6 = ["קרוב", "לזה", "שלו", "וקרוב", "לזה", "שלו"] ∧
     (words.drop 38).take 5 = ["הכא", "במאי", "עסקינן", "ששניהן", "שוין"] ∧
     (words.drop 43).take 4 = ["וליזיל", "בתר", "רובא", "דעלמא"]) ∧
    ((nearer a b ≠ nearer b a ↔ a ≠ b)) := by
  refine ⟨by decide, ?_⟩
  simp [nearer] <;> omega

end Talmud.AChickBetweenDovecotes
