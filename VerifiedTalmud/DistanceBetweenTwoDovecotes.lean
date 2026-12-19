import VerifiedTalmud.Catalog
/-! 23b:1. Take distances strictly inside and strictly beyond fifty as unambiguous and keep fifty on the inner side for this test. Use Rabbi Yirmeya’s subsequent question to exhibit a chick spanning the boundary. No rule for resolving that case is assumed. Restrict the two-loft comparison to equal populations, in view of Rabbi Ḥanina’s discussion of majority. Use half-units of value. The shares exhaust the value and are equal only on a distance tie. -/
namespace Talmud.DistanceBetweenTwoDovecotes
open Catalog

def words : List String := ["מתני׳", "ניפול", "הנמצא", "בתוך", "חמשים", "אמה", "הרי", "הוא", "של", "בעל", "השובך", "חוץ", "מחמשים", "אמה", "הרי", "הוא", "של", "מוצאו", "נמצא", "בין", "שני", "שובכות", "קרוב", "לזה", "שלו", "קרוב", "לזה", "שלו", "מחצה", "על", "מחצה", "שניהם", "יחלוקו:"]

def context23bp7 : List String := ["בעי", "ר'", "ירמיה", "רגלו", "אחת", "בתוך", "חמשים", "אמה", "ורגלו", "אחת", "חוץ", "מחמשים", "אמה", "מהו", "ועל", "דא", "אפקוהו", "לרבי", "ירמיה", "מבי", "מדרשא"]
def context23bp2 : List String := ["גמ׳", "אמר", "רבי", "חנינא", "רוב", "וקרוב", "הולכין", "אחר", "הרוב", "ואע\"ג", "דרובא", "דאורייתא", "וקורבא", "דאורייתא", "אפילו", "הכי", "רובא", "עדיף"]
def context23bp8 : List String := ["תא", "שמע", "נמצא", "בין", "שני", "שובכות", "קרוב", "לזה", "שלו", "וקרוב", "לזה", "שלו", "ואף", "על", "גב", "דחד", "מינייהו", "נפיש", "מחבריה", "הכא", "במאי", "עסקינן", "ששניהן", "שוין", "וליזיל", "בתר", "רובא", "דעלמא", "הכא", "במאי", "עסקינן"]
def atBoundary (near far : Nat) := near ≤ 50 ∧ 50 < far
def shares (a b : Nat) :=
  if a < b then (2,0) else if b < a then (0,2) else (1,1)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((context23bp7.drop 1).take 2 = ["ר'", "ירמיה"]) else
  if p = «rabbi-chanina-b-chama» then decide ((context23bp2.drop 2).take 2 = ["רבי", "חנינא"]) else
  false

theorem textualCase (d e : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 3).take 3 = ["בתוך", "חמשים", "אמה"] ∧
     (words.drop 11).take 3 = ["חוץ", "מחמשים", "אמה"]) ∧
    (((context23bp7.drop 3).take 10 = ["רגלו", "אחת", "בתוך", "חמשים", "אמה", "ורגלו", "אחת", "חוץ", "מחמשים", "אמה"]) ∧ (d < 50 → 50 < e → atBoundary d e ∧ ¬ atBoundary e d)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold atBoundary
  omega

theorem consequence (a b : Nat) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 18).take 4 = ["נמצא", "בין", "שני", "שובכות"] ∧
     (words.drop 22).take 6 = ["קרוב", "לזה", "שלו", "קרוב", "לזה", "שלו"] ∧
     (words.drop 28).take 5 = ["מחצה", "על", "מחצה", "שניהם", "יחלוקו:"]) ∧
    (((context23bp8.drop 22).take 2 = ["ששניהן", "שוין"]) ∧ ((shares a b).1 + (shares a b).2 = 2 ∧ ((shares a b).1 = (shares a b).2 ↔ a = b))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold shares
  split <;> first | omega | split <;> omega

end Talmud.DistanceBetweenTwoDovecotes
