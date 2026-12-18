import VerifiedTalmud.Catalog
/-! 84b:6–11. The earlier paragraph addresses whose opinions are combined. Check the distinct procedural clause in the baraita against the sea, pit, door and fire cases. Each comparison uses eight words. The discussion supplies distinct reasons for retaining each example. Compare the fire clause with the first three before the explanation extends the case to another courtyard. -/
namespace Talmud.FourExamplesAndTheRepeatedPermission
open Catalog

def paragraph6 : List String := ["ואין", "עושין", "דברים", "הללו", "לא", "ע\"י", "נכרים", "ולא", "ע\"י", "כותיים", "אלא", "ע\"י", "גדולי", "ישראל", "ואין", "אומרין", "יעשו", "דברים", "הללו", "לא", "ע\"פ", "נשים", "ולא", "ע\"פ", "כותיים", "אבל", "מצטרפין", "לדעת", "אחרת"]
def paragraph7 : List String := ["ת\"ר", "מפקחין", "פקוח", "נפש", "בשבת", "והזריז", "ה\"ז", "משובח", "ואין", "צריך", "ליטול", "רשות", "מב\"ד", "הא", "כיצד", "ראה", "תינוק", "שנפל", "לים", "פורש", "מצודה", "ומעלהו", "והזריז", "ה\"ז", "משובח", "ואין", "צריך", "ליטול", "רשות", "מב\"ד", "ואע\"ג", "דקא", "צייד", "כוורי", "ראה", "תינוק", "שנפל", "לבור", "עוקר", "חוליא", "ומעלהו", "והזריז", "ה\"ז", "משובח", "ואין", "צריך", "ליטול", "רשות", "מב\"ד", "אע\"ג", "דמתקן", "דרגא"]
def paragraph8 : List String := ["ראה", "שננעלה", "דלת", "בפני", "תינוק", "שוברה", "ומוציאו", "והזריז", "ה\"ז", "משובח", "ואין", "צריך", "ליטול", "רשות", "מב\"ד", "ואע\"ג", "דקא", "מיכוין", "למיתבר", "בשיפי", "מכבין", "ומפסיקין", "מפני", "הדליקה", "בשבת", "והזריז", "ה\"ז", "משובח", "ואין", "צריך", "ליטול", "רשות", "מב\"ד", "ואע\"ג", "דקא", "ממכיך", "מכוכי"]
def paragraph9 : List String := ["וצריכא", "דאי", "אשמועינן", "ים", "משום", "דאדהכי", "והכי", "אזל", "ליה", "אבל", "בור", "דקא", "יתיב", "אימא", "לא", "צריכא"]
def paragraph10 : List String := ["ואי", "אשמועינן", "בור", "משום", "דקא", "מיבעית", "אבל", "ננעלה", "דלת", "אפשר", "דיתיב", "בהאי", "גיסא", "ומשביש", "ליה", "באמגוזי", "צריכא"]
def paragraph11 : List String := ["מכבין", "ומפסיקין", "למה", "לי", "דאפי'", "לחצר", "אחרת"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev refrain1909 := (paragraph7.drop 5).take 8
abbrev cases1909 := [(paragraph7.drop 22).take 8, (paragraph7.drop 41).take 8,
  (paragraph8.drop 7).take 8, (paragraph8.drop 25).take 8]

theorem textualCase  :
    ((words.drop 25).take 4 = ["אבל", "מצטרפין", "לדעת", "אחרת"] ∧
     (words.drop 34).take 8 = ["והזריז", "ה\"ז", "משובח", "ואין", "צריך", "ליטול", "רשות", "מב\"ד"]) ∧
    (refrain1909.length = 8 ∧ cases1909 = List.replicate 4 refrain1909) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 121).take 6 = ["ים", "משום", "דאדהכי", "והכי", "אזל", "ליה"] ∧
     (words.drop 136).take 4 = ["בור", "משום", "דקא", "מיבעית"] ∧
     (words.drop 155).take 3 = ["דאפי'", "לחצר", "אחרת"]) ∧
    ((paragraph8.drop 25).take 8 = (paragraph7.drop 22).take 8 ∧ cases1909.take 3 = List.replicate 3 ((paragraph8.drop 25).take 8)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourExamplesAndTheRepeatedPermission
