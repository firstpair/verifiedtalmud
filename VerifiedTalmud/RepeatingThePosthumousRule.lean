import VerifiedTalmud.Catalog
/-! 3a:8. Fix failure to return within the twelve months. Under this version of Rava’s view, illness can excuse the failure. Without present effect the death case gives the same negative answer on both views about illness. Compare a reading with present force against one with none, including the explicit from now in the next clause. The two readings separate on death regardless of the illness rule. -/
namespace Talmud.RepeatingThePosthumousRule
open Catalog

def words : List String := ["אין", "גט", "לאחר", "מיתה", "הא", "תנא", "ליה", "רישא", "דלמא", "לאפוקי", "מדרבותינו"]
def context3ap5 : List String := ["איכא", "דאמרי", "אמר", "רבא", "וכן", "לענין", "גיטין", "אלמא", "קסבר", "רבא", "יש", "אונס", "בגיטין"]
def context3ap6 : List String := ["מיתיבי", "הרי", "זה", "גיטיך", "אם", "לא", "באתי", "מכאן", "ועד", "שנים", "עשר", "חדש", "ומת", "בתוך", "שנים", "עשר", "חדש", "אינו", "גט", "מת", "הוא", "דאינו", "גט", "הא", "חלה", "הרי", "זה", "גט"]
def context3ap7 : List String := ["לעולם", "אימא", "לך", "חלה", "נמי", "אינו", "גט", "והיא", "גופה", "קמ\"ל", "דאין", "גט", "לאחר", "מיתה"]
def context3ap9 : List String := ["ת\"ש", "מעכשיו", "אם", "לא", "באתי", "מכאן", "ועד", "שנים", "עשר", "חדש", "ומת", "בתוך", "שנים", "עשר", "חדש", "הרי", "זה", "גט", "מאי", "לאו", "הוא", "הדין", "לחלה", "לא", "מת", "דוקא", "דלא", "ניחא", "ליה", "דתפול", "קמי", "יבם"]


def effective (present death excuseIllness : Bool) :=
  if death then present else !excuseIllness

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context3ap5.drop 2).take 2 = ["אמר", "רבא"]) else
  false

theorem noInference (i : Bool) :
    (inPassage «rava» = true ∧
     (context3ap6.drop 12).take 7 = ["ומת", "בתוך", "שנים", "עשר", "חדש", "אינו", "גט"] ∧
     (context3ap7.drop 3).take 4 = ["חלה", "נמי", "אינו", "גט"] ∧
     (words.drop 0).take 8 = ["אין", "גט", "לאחר", "מיתה", "הא", "תנא", "ליה", "רישא"]) ∧
    (effective false true i = false ∧ effective false false i = !i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem otherPurpose (d i : Bool) :
    ((context3ap6.drop 12).take 7 = ["ומת", "בתוך", "שנים", "עשר", "חדש", "אינו", "גט"] ∧
     (context3ap9.drop 1).take 17 = ["מעכשיו", "אם", "לא", "באתי", "מכאן", "ועד", "שנים", "עשר", "חדש", "ומת", "בתוך", "שנים", "עשר", "חדש", "הרי", "זה", "גט"] ∧
     (words.drop 8).take 3 = ["דלמא", "לאפוקי", "מדרבותינו"]) ∧
    (effective true d i ≠ effective false d i ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases i <;> decide

end Talmud.RepeatingThePosthumousRule
