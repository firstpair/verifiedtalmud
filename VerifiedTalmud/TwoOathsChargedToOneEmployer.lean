import VerifiedTalmud.Catalog
/-! 3a:10–13. The challenge to both Rabbi Yosei and the Rabbis compares holding funds until Elijah comes with two sworn recoveries from one employer. Assume the disputed wage is positive. The shopkeeper acted for the employer without instructions to use witnesses. The worker contracted with that employer as well. Holding fixed whether the shopkeeper swears, the worker’s oath adds a full wage. -/
namespace Talmud.TwoOathsChargedToOneEmployer
open Catalog

def paragraph10 : List String := ["בין", "לרבנן", "ובין", "לר'", "יוסי", "התם", "גבי", "חנוני", "על", "פנקסו", "דקתני", "זה", "נשבע", "ונוטל", "וזה", "נשבע", "ונוטל"]
def paragraph11 : List String := ["מ\"ש", "דלא", "אמרינן", "נפקיה", "לממונא", "מבעה\"ב", "ויהא", "מונח", "עד", "שיבא", "אליהו", "דהא", "בודאי", "איכא", "רמאי"]
def paragraph12 : List String := ["אמרי", "התם", "היינו", "טעמא", "דאמר", "ליה", "חנוני", "לבעה\"ב", "אנא", "שליחותא", "דידך", "קא", "עבדינא", "מאי", "אית", "לי", "גבי", "שכיר", "אע\"ג", "דקא", "משתבע", "לי", "לא", "מהימן", "לי", "בשבועה", "את", "האמנתיה", "דלא", "אמרת", "לי", "בסהדי", "הב", "ליה"]
def paragraph13 : List String := ["ושכיר", "נמי", "א\"ל", "לבעה\"ב", "אנא", "עבדי", "עבידתא", "גבך", "מאי", "אית", "לי", "גבי", "חנוני", "אע\"ג", "דמשתבע", "לי", "לא", "מהימן", "לי", "הלכך", "תרוייהו", "משתבעי", "ושקלי", "מבעל", "הבית:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
def context3ap10 : List String := ["בין", "לרבנן", "ובין", "לר'", "יוסי", "התם", "גבי", "חנוני", "על", "פנקסו", "דקתני", "זה", "נשבע", "ונוטל", "וזה", "נשבע", "ונוטל"]
def context3ap11 : List String := ["מ\"ש", "דלא", "אמרינן", "נפקיה", "לממונא", "מבעה\"ב", "ויהא", "מונח", "עד", "שיבא", "אליהו", "דהא", "בודאי", "איכא", "רמאי"]
def due (sworn : Bool) (sumDue : Nat) := if sworn then sumDue else 0
def outlay (agent worker : Bool) (w : Nat) := due agent w + due worker w
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((context3ap10.drop 3).take 2 = ["לר'", "יוסי"]) else
  if p = «elijah» then decide ((context3ap11.drop 10).take 1 = ["אליהו"]) else
  false

theorem textualCase (w : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 6).take 4 = ["גבי", "חנוני", "על", "פנקסו"] ∧
     (words.drop 11).take 6 = ["זה", "נשבע", "ונוטל", "וזה", "נשבע", "ונוטל"] ∧
     (words.drop 23).take 5 = ["ויהא", "מונח", "עד", "שיבא", "אליהו"]) ∧
    (0 < w → w < outlay true true w ∧ outlay true true w = 2 * w) := by
  refine ⟨by decide, ?_⟩
  simp [outlay, due] <;> omega

theorem consequence (a : Bool) (w : Nat) :
    ((words.drop 40).take 5 = ["אנא", "שליחותא", "דידך", "קא", "עבדינא"] ∧
     (words.drop 60).take 6 = ["דלא", "אמרת", "לי", "בסהדי", "הב", "ליה"] ∧
     (words.drop 70).take 4 = ["אנא", "עבדי", "עבידתא", "גבך"] ∧
     (words.drop 86).take 5 = ["תרוייהו", "משתבעי", "ושקלי", "מבעל", "הבית:"]) ∧
    (outlay a true w = outlay a false w + w) := by
  refine ⟨by decide, ?_⟩
  simp [outlay, due]

end Talmud.TwoOathsChargedToOneEmployer
