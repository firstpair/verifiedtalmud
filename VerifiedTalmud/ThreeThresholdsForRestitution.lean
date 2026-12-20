import VerifiedTalmud.Catalog
/-! 95a:2, 95a:4–5, 95a:8. Measure sowing area in quarter-kav units. At nine kav the parts can constitute a separate plot. The general discrepancy rule also addresses smaller adjustments. Fix the comparison price and assume the discrepancy is known at a sixth. Below it the loss is waived, above it the transaction fails, and at it the buyer recovers the whole difference. Before the qualifications that follow, compare three standards per hundred, namely all sound wine, ten souring barrels, and acceptance even of vinegar under an unqualified designation of this cellar. -/
namespace Talmud.ThreeThresholdsForRestitution
open Catalog

def paragraph2 : List String := ["דכיון", "דחזי", "ליה", "לאיצטרופי", "בתשעת", "קבין", "הויא", "לה", "ארעא", "חשיבתא", "באפי", "נפשא", "והדרא"]
def paragraph4 : List String := ["אמאי", "ליהדר", "עד", "פחות", "משתות", "ש\"מ", "כל", "היכי", "דבעי", "לאהדורי", "כולה", "מהדר"]
def paragraph5 : List String := ["הכי", "השתא", "התם", "מעיקרא", "שוה", "בשוה", "א\"ל", "מיהו", "פחות", "משתות", "לא", "ידיעה", "במנה", "ומחיל", "איניש", "שתות", "ידיעה", "ולא", "מחיל", "איניש", "יתר", "משתות", "מקח", "טעות", "הוא", "ובטל", "מקח"]
def paragraph8 : List String := ["מרתף", "של", "יין", "וכו':", "היכי", "דמי", "אי", "דא\"ל", "מרתף", "של", "יין", "סתם", "קשיא", "אי", "דאמר", "ליה", "מרתף", "זה", "של", "יין", "קשיא"]
def context95ap1 : List String := ["התם", "הן", "חסר", "הן", "יתיר", "א\"ל", "מיהו", "רביע", "לא", "חשיב", "יתר", "מרביע", "חשיב"]
def context95ap3 : List String := ["ת\"ש", "האונאה", "פחות", "משתות", "נקנה", "מקח", "יותר", "משתות", "בטל", "מקח", "שתות", "קנה", "ומחזיר", "אונאה"]
def context95ap9 : List String := ["אי", "דאמר", "ליה", "מרתף", "זה", "קשיא", "דתניא", "מרתף", "של", "יין", "אני", "מוכר", "לך", "נותן", "לו", "יין", "שכולו", "יפה", "מרתף", "זה", "של", "יין", "אני", "מוכר", "לך", "נותן", "לו", "יין", "הנמכר", "בחנות", "מרתף", "זה", "אני", "מוכר", "לך", "אפילו", "כולו", "חומץ", "הגיעו"]
def context95ap10 : List String := ["לעולם", "דא\"ל", "מרתף", "של", "יין", "סתם", "ותני", "ברישא", "דברייתא", "ומקבל", "עליו", "עשר", "קוססות", "למאה"]
def words : List String := paragraph2 ++ paragraph4 ++ paragraph5 ++ paragraph8

def plotSize (quarters : Nat) := quarters ≥ 36
def keepsSale (price gap : Nat) := 6 * gap ≤ price
def wholeLoss (price gap : Nat) := price ≤ 6 * gap

theorem combine (a b : Nat) :
    ((context95ap1.drop 10).take 3 = ["יתר", "מרביע", "חשיב"] ∧
     (words.drop 0).take 6 = ["דכיון", "דחזי", "ליה", "לאיצטרופי", "בתשעת", "קבין"]) ∧
    ((plotSize (a+b) ↔ 36 ≤ a+b) ∧ (a < 36 → (plotSize (a+b) ↔ 36-a ≤ b))) := by
  refine ⟨by decide, ?_⟩
  unfold plotSize
  omega

theorem oneSixth (p d : Nat) :
    ((context95ap3.drop 10).take 4 = ["שתות", "קנה", "ומחזיר", "אונאה"] ∧
     (words.drop 13).take 5 = ["אמאי", "ליהדר", "עד", "פחות", "משתות"] ∧
     (words.drop 40).take 10 = ["שתות", "ידיעה", "ולא", "מחיל", "איניש", "יתר", "משתות", "מקח", "טעות", "הוא"]) ∧
    (0 < p → (keepsSale p d ∧ wholeLoss p d ↔ p = 6*d)) := by
  refine ⟨by decide, ?_⟩
  unfold keepsSale wholeLoss
  omega

theorem cellar (bad : Nat) :
    ((context95ap9.drop 30).take 9 = ["מרתף", "זה", "אני", "מוכר", "לך", "אפילו", "כולו", "חומץ", "הגיעו"] ∧
     (context95ap10.drop 9).take 5 = ["ומקבל", "עליו", "עשר", "קוססות", "למאה"] ∧
     (words.drop 58).take 15 = ["אי", "דא\"ל", "מרתף", "של", "יין", "סתם", "קשיא", "אי", "דאמר", "ליה", "מרתף", "זה", "של", "יין", "קשיא"]) ∧
    (bad = 10 → 0 < bad ∧ bad < 100 ∧ 100-bad = 90) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThreeThresholdsForRestitution
