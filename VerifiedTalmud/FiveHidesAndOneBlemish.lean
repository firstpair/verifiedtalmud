import VerifiedTalmud.Catalog
/-! 88b:20–24. Take the post-sprinkling mixture distinguished by Abaye. Exactly one owner needs a replacement. The same surplus counts unnecessary individual offerings in one proposal and diners outside the entitled group in the other. Follow the next objection concerning the breast and leg. A priest may receive these from a peace offering, but must be registered to eat the Paschal lamb. This is the issue before the subsequent proposal to add a priest. -/
namespace Talmud.FiveHidesAndOneBlemish
open Catalog

def paragraph20 : List String := ["אמר", "מר", "ופטורין", "מלעשות", "פסח", "שני", "והא", "איכא", "חד", "דלא", "נפיק"]
def paragraph21 : List String := ["משום", "דלא", "איפשר", "היכי", "ליעביד", "ליתי", "כל", "חד", "וחד", "פסח", "קא", "מייתי", "חולין", "לעזרה", "דארבעה", "מינייהו", "עבדי", "להו"]
def paragraph22 : List String := ["ליתי", "כולהו", "חד", "פסח", "נמצא", "פסח", "נאכל", "שלא", "למנויו"]
def paragraph23 : List String := ["האי", "מאי", "ניתי", "כל", "חד", "מינייהו", "פסחו", "וניתני", "ונימא", "אי", "דידי", "בעל", "מום", "האי", "דאייתי", "השתא", "ניהוי", "פסח", "ואי", "דידי", "תם", "האי", "דאייתי", "השתא", "ניהוי", "שלמים"]
def paragraph24 : List String := ["לא", "אפשר"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22 ++ paragraph23 ++ paragraph24
def context88bp18 : List String := ["אמר", "אביי", "לא", "שנו", "אלא", "שנתערבו", "לאחר", "זריקה", "דבעידנא", "דאיזריק", "דם", "מיהא", "הוה", "חזי", "לאכילה", "אבל", "נתערבו", "לפני", "זריקה", "חייבין", "לעשות", "פסח", "שני"]
def context88bp17 : List String := ["איכא", "דמתני", "לה", "אברייתא", "חמשה", "שנתערבו", "עורות", "פסחיהן", "זה", "בזה", "ונמצאת", "יבלת", "באחד", "מהן", "כולן", "יוצאין", "לבית", "השריפה", "ופטורין", "מלעשות", "פסח", "שני"]
def context89ap1 : List String := ["משום", "דאיכא", "חזה", "ושוק", "דכהנים", "הוא", "דאכלי", "ליה"]
def surplus (participants : Nat) := participants - 1
def priestShare (peace registered : Bool) := peace || registered
def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context88bp18.drop 0).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 6).take 5 = ["והא", "איכא", "חד", "דלא", "נפיק"] ∧
     (words.drop 25).take 4 = ["דארבעה", "מינייהו", "עבדי", "להו"] ∧
     (words.drop 34).take 4 = ["פסח", "נאכל", "שלא", "למנויו"]) ∧
    (((context88bp17.drop 4).take 6 = ["חמשה", "שנתערבו", "עורות", "פסחיהן", "זה", "בזה"]) ∧ (surplus 5 = 4 ∧ (1 < n → 0 < surplus n))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold surplus
  omega

theorem consequence (r : Bool) :
    ((words.drop 47).take 4 = ["אי", "דידי", "בעל", "מום"] ∧
     (words.drop 62).take 2 = ["ניהוי", "שלמים"] ∧
     (words.drop 64).take 2 = ["לא", "אפשר"]) ∧
    (((context89ap1.drop 0).take 8 = ["משום", "דאיכא", "חזה", "ושוק", "דכהנים", "הוא", "דאכלי", "ליה"]) ∧ (priestShare true r ≠ priestShare false r ↔ r = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.FiveHidesAndOneBlemish
