import VerifiedTalmud.Catalog
/-! 12a:10–11, 12a:12–13, 12a:16, 12a:19. Model the reply about exile to a city of refuge. Set aside earnings up to the amount needed. The excess remains exactly the ordinary remainder, without increasing the stated allowance on account of exile. The counterexample in the reply uses insufficient earnings. With that assumption either value of the direction is compatible with the obligation for the wife, blocking the inference about the first clause. With the qualification supplied by the preceding answer, the test is sufficiency. The proposed further objection from the verse about remaining indoors does not enter the stated rule. Take the reply’s case where the earnings already go to food but fall short. Represent the disagreement with Rabban Shimon ben Gamliel by whether aid depends on being free. Only that condition makes release affect access to aid. -/
namespace Talmud.TheSurplusAndTheFamineQuestion
open Catalog

def paragraph10 : List String := ["העדפה", "פשיטא", "מהו", "דתימא", "כיון", "דכי", "לית", "ליה", "לא", "יהיב", "ליה", "כי", "אית", "ליה", "נמי", "לא", "לישקול", "מיניה", "קמ\"ל"]
def paragraph11 : List String := ["ומ\"ש", "לערי", "מקלט", "סד\"א", "(דברים", "ד,", "מב)", "וחי", "עביד", "ליה", "חיותא", "טפי", "קמ\"ל"]
def paragraph12 : List String := ["והא", "מדקתני", "סיפא", "אבל", "אשה", "שגלתה", "לערי", "מקלט", "בעלה", "חייב", "במזונותיה", "מכלל", "דלא", "אמר", "לה", "דאי", "אמר", "לה", "בעלה", "אמאי", "חייב"]
def paragraph13 : List String := ["ומדסיפא", "דלא", "אמר", "לה", "רישא", "נמי", "דלא", "אמר", "ליה"]
def paragraph16 : List String := ["מספקת", "מאי", "למימרא", "מהו", "דתימא", "(תהלים", "מה,", "יד)", "כל", "כבודה", "בת", "מלך", "פנימה", "קמ\"ל"]
def paragraph19 : List String := ["ותיסברא", "האי", "או", "פרנסני", "או", "הוציאני", "לחירות", "או", "פרנסני", "או", "תן", "לי", "מעשה", "ידי", "בפרנסתי", "מיבעי", "ליה", "ועוד", "מאי", "שנא", "בשני", "בצורת"]
def context12ap17 : List String := ["לימא", "כתנאי", "רבן", "שמעון", "בן", "גמליאל", "אומר", "יכול", "העבד", "לומר", "לרבו", "בשני", "בצורת", "או", "פרנסני", "או", "הוציאני", "לחירות", "וחכמים", "אומרים", "הרשות", "ביד", "רבו"]
def context12ap8 : List String := ["תא", "שמע", "עבד", "שגלה", "לערי", "מקלט", "אין", "רבו", "חייב", "לזונו", "ולא", "עוד", "אלא", "שמעשה", "ידיו", "לרבו", "ש\"מ", "יכול", "הרב", "לומר", "לעבד", "עשה", "עמי", "ואיני", "זנך", "הכא", "במאי", "עסקינן", "דאמר", "לו", "צא", "מעשה", "ידיך", "למזונותיך"]
def context12ap14 : List String := ["לעולם", "דאמר", "ליה", "ואשה", "בדלא", "ספקה"]
def context12ap15 : List String := ["והא", "מדקתני", "סיפא", "ואם", "אמר", "לה", "צאי", "מעשה", "ידיך", "במזונותיך", "רשאי", "מכלל", "דרישא", "דלא", "אמר", "לה", "ה\"ק", "ואם", "מספקת", "ואמר", "לה", "צאי", "מעשה", "ידיך", "במזונותיך", "רשאי"]
def context12ap20 : List String := ["אלא", "הכא", "במאי", "עסקינן", "דאמר", "לו", "צא", "מעשה", "ידיך", "למזונותיך", "ובשני", "בצורת", "לא", "ספק"]
def context12ap21 : List String := ["רשב\"ג", "סבר", "או", "פרנסני", "או", "הוציאני", "לחירות", "כי", "היכי", "דחזו", "לי", "אינשי", "ומרחמין", "עלי", "ורבנן", "סברי", "מאן", "דמרחם", "אבני", "חרי", "אעבד", "נמי", "רחומי", "מרחם"]
def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph16 ++ paragraph19

def excess (earned needs : Nat) := earned-needs
def stillOwed (directed sufficient : Bool) := !(directed && sufficient)
def relief (freed aidOnlyToFree : Bool) := freed || !aidOnlyToFree

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((context12ap17.drop 2).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem excessOnly (e n : Nat) :
    ((context12ap8.drop 30).take 4 = ["צא", "מעשה", "ידיך", "למזונותיך"] ∧
     (words.drop 0).take 2 = ["העדפה", "פשיטא"] ∧
     (words.drop 19).take 3 = ["ומ\"ש", "לערי", "מקלט"] ∧
     (words.drop 27).take 5 = ["עביד", "ליה", "חיותא", "טפי", "קמ\"ל"]) ∧
    (min e n + excess e n = e ∧ (0 < excess e n ↔ n < e)) := by
  refine ⟨by decide, ?_⟩
  unfold excess
  omega

theorem weakInference (d : Bool) :
    ((context12ap14.drop 0).take 6 = ["לעולם", "דאמר", "ליה", "ואשה", "בדלא", "ספקה"] ∧
     (words.drop 35).take 8 = ["אבל", "אשה", "שגלתה", "לערי", "מקלט", "בעלה", "חייב", "במזונותיה"] ∧
     (words.drop 57).take 5 = ["רישא", "נמי", "דלא", "אמר", "ליה"]) ∧
    (stillOwed d false = true ∧ stillOwed true true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem sufficientIncome (s : Bool) :
    ((context12ap15.drop 17).take 4 = ["ואם", "מספקת", "ואמר", "לה"] ∧
     (words.drop 62).take 3 = ["מספקת", "מאי", "למימרא"] ∧
     (words.drop 70).take 6 = ["כל", "כבודה", "בת", "מלך", "פנימה", "קמ\"ל"]) ∧
    (stillOwed true s ≠ stillOwed false s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem release (f : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (context12ap20.drop 10).take 4 = ["ובשני", "בצורת", "לא", "ספק"] ∧
     (context12ap21.drop 7).take 7 = ["כי", "היכי", "דחזו", "לי", "אינשי", "ומרחמין", "עלי"] ∧
     (words.drop 78).take 5 = ["או", "פרנסני", "או", "הוציאני", "לחירות"] ∧
     (words.drop 93).take 5 = ["ועוד", "מאי", "שנא", "בשני", "בצורת"]) ∧
    (relief true f ≠ relief false f ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TheSurplusAndTheFamineQuestion
