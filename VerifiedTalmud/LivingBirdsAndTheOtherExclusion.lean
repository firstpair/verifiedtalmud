import VerifiedTalmud.Catalog
/-! 140a:3–4, 140a:5, 140a:6–7. Assume the negative prohibition is already available for each candidate. The proposed double consequence adds an affirmative restriction for the bird that fits the immediate context of slaughter. Compare physical integrity with the proposed reading about being fit for one’s mouth. The first predicate can hold with either value of the other in the absence of an added premise. For the proposed alternative reading, life alone leaves room for a tereifa only under the survival view. Once the school of Rabbi Yishmael supplies the independent comparison of enabling with atoning rites, neither view needs that word for this exclusion. -/
namespace Talmud.LivingBirdsAndTheOtherExclusion
open Catalog

def paragraph3 : List String := ["מאי", "היא", "אי", "טרפה", "בהדיא", "כתיב", "ואי", "בשחוטה", "דמצורע", "מסיפא", "דקרא", "נפקא", "(דברים", "יד,", "יב)", "וזה", "אשר", "לא", "תאכלו", "מהם", "לרבות", "שחוטת", "מצורע"]
def paragraph4 : List String := ["לעולם", "בשחוטה", "דמצורע", "ולעבור", "עליו", "בעשה", "ובלא", "תעשה", "ולוקמה", "בטרפה", "ולעבור", "עליו", "בעשה", "ולא", "תעשה", "דבר", "הלמד", "מענינו", "ובענינא", "דשחוטה", "כתיב"]
def paragraph5 : List String := ["ת\"ש", "(ויקרא", "יד,", "ד)", "שתי", "צפרים", "חיות", "מאי", "חיות", "לאו", "שחיות", "בפיך", "מכלל", "דאיכא", "לאו", "שחיות", "בפיך", "לא", "מאי", "חיות", "שחיין", "ראשי", "אברים", "שלהן"]
def paragraph6 : List String := ["ת\"ש", "מסיפא", "טהורות", "מכלל", "דאיכא", "טמאות", "לא", "מכלל", "דאיכא", "טרפות"]
def paragraph7 : List String := ["טרפות", "מחיות", "נפקא", "הניחא", "למאן", "דאמר", "טרפה", "חיה", "אלא", "למ\"ד", "טרפה", "אינה", "חיה", "מאי", "איכא", "למימר", "ועוד", "בין", "למ\"ד", "טרפה", "חיה", "בין", "למ\"ד", "אינה", "חיה", "מדתנא", "דבי", "ר'", "ישמעאל", "נפקא"]
def context140ap8 : List String := ["דתנא", "דבי", "רבי", "ישמעאל", "נאמר", "מכשיר", "ומכפר", "בפנים", "ונאמר", "מכשיר", "ומכפר", "בחוץ"]
def context140ap2 : List String := ["ת\"ש", "(דברים", "יד,", "יא)", "כל", "צפור", "טהורה", "מכלל", "דאיכא", "טמאה", "לא", "מכלל", "דאיכא", "אסורה"]
def context140ap9 : List String := ["מה", "מכשיר", "ומכפר", "האמור", "בפנים", "עשה", "בו", "מכשיר", "כמכפר", "אף", "מכשיר", "ומכפר", "האמור", "בחוץ", "עשה", "בו", "מכשיר", "כמכפר"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7

def twin (ban contextFits : Bool) := (ban, ban && contextFits)
def soundTips (intact kosher : Bool) := (intact,kosher)
def stillPossible (canLive independent : Bool) := canLive && !independent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((context140ap8.drop 1).take 3 = ["דבי", "רבי", "ישמעאל"]) else
  false

theorem doubleForce (fits : Bool) :
    ((context140ap2.drop 11).take 3 = ["מכלל", "דאיכא", "אסורה"] ∧
     (words.drop 7).take 5 = ["בשחוטה", "דמצורע", "מסיפא", "דקרא", "נפקא"] ∧
     (words.drop 26).take 5 = ["ולעבור", "עליו", "בעשה", "ובלא", "תעשה"] ∧
     (words.drop 38).take 3 = ["דבר", "הלמד", "מענינו"]) ∧
    ((twin true fits = (true,true) ↔ fits = true) ∧ (twin true fits).1 = true) := by
  refine ⟨by decide, ?_⟩
  cases fits <;> decide

theorem tips (k : Bool) :
    ((words.drop 48).take 3 = ["שתי", "צפרים", "חיות"] ∧
     (words.drop 64).take 4 = ["שחיין", "ראשי", "אברים", "שלהן"]) ∧
    ((soundTips true k).1 = true ∧ ((soundTips true k).2 = true ↔ k = true)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem secondSource (s : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (context140ap9.drop 9).take 5 = ["אף", "מכשיר", "ומכפר", "האמור", "בחוץ"] ∧
     (words.drop 70).take 8 = ["טהורות", "מכלל", "דאיכא", "טמאות", "לא", "מכלל", "דאיכא", "טרפות"] ∧
     (words.drop 95).take 13 = ["בין", "למ\"ד", "טרפה", "חיה", "בין", "למ\"ד", "אינה", "חיה", "מדתנא", "דבי", "ר'", "ישמעאל", "נפקא"]) ∧
    (stillPossible s false = s ∧ stillPossible s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LivingBirdsAndTheOtherExclusion
