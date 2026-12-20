import VerifiedTalmud.Catalog
import VerifiedTalmud.ChangingTheFloorAndBringingWallsNear
/-! 23a:11. In the dispute about Rabbi Meir, fix that escape and crouching are already precluded. Compare a rule also concerned about death with one concerned only about escape. Follow the continuation and measure the gap in handbreadths. Require an initially acceptable gap. The loss occurs exactly when growth of the gap reaches its remaining margin. -/
namespace Talmud.AChangeInTheGapAboveThePartition
open Catalog

def words : List String := ["ודלמא", "רבעה", "דמתיחה", "באשלי", "מלעיל", "ולמאן", "דאמר", "גזרה", "שמא", "תמות", "נמי", "הא", "מתיחה", "באשלי", "מלעיל", "זמנין", "דמוקים", "בפחות", "משלשה", "סמוך", "לסכך"]
def context23ap8 : List String := ["מ\"ט", "דר'", "מאיר", "אביי", "אמר", "שמא", "תמות", "רבי", "זירא", "אמר", "שמא", "תברח", "בפיל", "קשור", "כולי", "עלמא", "לא", "פליגי", "דאי", "נמי", "מיית", "יש", "בנבלתו", "י'", "כי", "פליגי", "בפיל", "שאינו", "קשור", "למאן", "דאמר", "שמא", "תמות", "לא", "חיישינן", "למאן", "דאמר", "גזרה", "שמא", "תברח", "חיישינן"]
def context23ap9 : List String := ["למאן", "דאמר", "גזרה", "שמא", "תמות", "ניחוש", "שמא", "תברח", "אלא", "בפיל", "שאינו", "קשור", "כולי", "עלמא", "לא", "פליגי", "כי", "פליגי", "בבהמה", "קשורה", "למ\"ד", "גזרה", "שמא", "תמות", "חיישינן", "למ\"ד", "גזרה", "שמא", "תברח", "לא", "חיישינן"]
def context23bp1 : List String := ["וכיון", "דמייתא", "כווצא", "ולאו", "אדעתיה"]


open ChangingTheFloorAndBringingWallsNear

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context23ap8.drop 3).take 2 = ["אביי", "אמר"]) else
  if p = «rav-zera» then decide ((context23ap8.drop 7).take 2 = ["רבי", "זירא"]) else
  if p = «rabbi-meir» then decide ((context23ap8.drop 1).take 2 = ["דר'", "מאיר"]) else
  false

theorem twoConcerns (death : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-zera» = true ∧
     (context23ap9.drop 16).take 4 = ["כי", "פליגי", "בבהמה", "קשורה"] ∧
     (words.drop 0).take 5 = ["ודלמא", "רבעה", "דמתיחה", "באשלי", "מלעיל"]) ∧
    ((false || death) ≠ false ↔ death = true) := by
  refine ⟨by decide, ?_⟩
  cases death <;> decide

theorem lossOfContinuity (g d : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rav-zera» = true ∧
     (context23bp1.drop 0).take 5 = ["וכיון", "דמייתא", "כווצא", "ולאו", "אדעתיה"] ∧
     (words.drop 15).take 6 = ["זמנין", "דמוקים", "בפחות", "משלשה", "סמוך", "לסכך"]) ∧
    (near g 3 = true → (near (g+d) 3 = false ↔ 3-g ≤ d)) := by
  refine ⟨by decide, ?_⟩
  simp [near] <;> omega

end Talmud.AChangeInTheGapAboveThePartition
