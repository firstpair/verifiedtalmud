import VerifiedTalmud.Catalog
import VerifiedTalmud.RepeatingReceiptAfterMisplacement
/-! 27b:11, 27b:12–13, 27b:14–15, 27b:16. In Rabbi Eliezer’s rule, the handful is the example ordinarily unsuitable for that altar. A test requiring suitability alone would disagree in that case. For the altar’s retention of disqualified items compare the outer altar’s suitability filter with the broader inner rule. Use this only within the proposed reading. For qualifying quantities and acts, compare the two lists with the earlier baraita’s ordered pair of invalidity and karet. The classification of the skin is investigated separately. Distinguish intended human consumption from an altar portion. Model the initial difficulty with exchanging the two types of consumption. -/
namespace Talmud.InnerAltarAndTheTailSkin
open Catalog

def paragraph11 : List String := ["אי", "מהתם", "הוה", "אמינא", "ה\"מ", "דם", "דחזי", "ליה", "אבל", "קומץ", "דלא", "חזי", "ליה", "אימא", "לא", "קמ\"ל"]
def paragraph12 : List String := ["מיתיבי", "קטרת", "זרה", "שעלה", "לגבי", "מזבח", "תרד", "שאין", "לך", "מקדש", "פסולין", "אלא", "מזבח", "החיצון", "בראוי", "לו", "חיצון", "אין", "פנימי", "לא"]
def paragraph13 : List String := ["תריץ", "הכי", "קטרת", "זרה", "שעלתה", "למזבח", "החיצון", "תרד", "שאין", "מזבח", "החיצון", "מקדש", "פסולין", "אלא", "הראוי", "לו", "והפנימי", "בין", "ראוי", "לו", "בין", "שאין", "ראוי", "לו", "מאי", "טעמא", "האי", "רצפה", "והאי", "כלי", "שרת:"]
def paragraph14 : List String := ["מתני׳", "השוחט", "את", "הזבח", "לזרוק", "דמו", "בחוץ", "או", "מקצת", "דמו", "בחוץ", "להקטיר", "אימוריו", "בחוץ", "או", "מקצת", "אימוריו", "בחוץ", "לאכול", "בשרו", "בחוץ", "או", "כזית", "מבשרו", "בחוץ", "או", "לאכול", "כזית", "מעור", "האליה", "בחוץ", "פסול", "ואין", "בו", "כרת"]
def paragraph15 : List String := ["לזרוק", "דמו", "למחר", "מקצת", "דמו", "למחר", "להקטיר", "אימוריו", "למחר", "או", "מקצת", "אימוריו", "למחר", "לאכול", "בשרו", "למחר", "או", "כזית", "מבשרו", "למחר", "או", "לאכול", "כזית", "מעור", "האליה", "למחר", "פיגול", "וחייבין", "עליו", "כרת:"]
def paragraph16 : List String := ["גמ׳", "סברוה", "עור", "אליה"]
def context27bp9 : List String := ["א\"ר", "אליעזר", "מזבח", "הפנימי", "מקדש", "פסולין"]
def context28ap1 : List String := ["כאליה", "דמי", "והא", "קא", "מחשב", "מאכילת", "מזבח", "לאדם"]
def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16

def retain (inner suitable : Bool) := inner || suitable
def properConsumer (altarPortion human : Bool) := decide (altarPortion ≠ human)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context27bp9.drop 1).take 1 = ["אליעזר"]) else
  false

theorem aHandful (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context27bp9.drop 2).take 4 = ["מזבח", "הפנימי", "מקדש", "פסולין"] ∧
     (words.drop 5).take 8 = ["דם", "דחזי", "ליה", "אבל", "קומץ", "דלא", "חזי", "ליה"]) ∧
    (retain true s ≠ s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem foreignIncense (i s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 17).take 6 = ["קטרת", "זרה", "שעלה", "לגבי", "מזבח", "תרד"] ∧
     (words.drop 52).take 8 = ["והפנימי", "בין", "ראוי", "לו", "בין", "שאין", "ראוי", "לו"]) ∧
    (retain i s = false ↔ i = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases s <;> decide

theorem pairedLists :
    ((words.drop 93).take 5 = ["לאכול", "כזית", "מעור", "האליה", "בחוץ"] ∧
     (words.drop 98).take 4 = ["פסול", "ואין", "בו", "כרת"] ∧
     (words.drop 123).take 5 = ["לאכול", "כזית", "מעור", "האליה", "למחר"] ∧
     (words.drop 128).take 4 = ["פיגול", "וחייבין", "עליו", "כרת:"]) ∧
    (RepeatingReceiptAfterMisplacement.timing false = (true,false) ∧ RepeatingReceiptAfterMisplacement.timing true = (true,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem initialAssumption (altar : Bool) :
    ((context28ap1.drop 0).take 2 = ["כאליה", "דמי"] ∧
     (context28ap1.drop 5).take 3 = ["מאכילת", "מזבח", "לאדם"] ∧
     (words.drop 133).take 3 = ["סברוה", "עור", "אליה"]) ∧
    (properConsumer altar true = false ↔ altar = true) := by
  refine ⟨by decide, ?_⟩
  cases altar <;> decide

end Talmud.InnerAltarAndTheTailSkin
