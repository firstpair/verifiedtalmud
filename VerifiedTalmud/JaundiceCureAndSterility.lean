import VerifiedTalmud.Catalog
/-! 110b:3–6. The remedy makes the patient sterile. The second flag says sterility was intended; the answer treats it as unintended. The objection cites the prohibition. The reply limits it to an intended act, with Rabbi Yoḥanan’s rooster case as support. -/
namespace Talmud.JaundiceCureAndSterility
open Catalog

def paragraph3 : List String := ["לירקונא", "תרין", "בשיכרא", "ומעיקר", "ואי", "לא", "לייתי", "רישא", "דשיבוטא", "דמילחא", "ולישלוק", "בשיכרא", "ולישתי", "ואי", "לא", "לייתי", "מוניני", "דקמצי", "ואי", "ליכא", "מוניני", "דקמצי", "לייתי", "מוניני", "דנקירי", "וליעייליה", "לבי", "בני", "ולישפייה", "ואי", "ליכא", "בי", "בני", "לוקמיה", "בין", "תנורא", "לגודא", "אמר", "רבי", "יוחנן", "הרוצה", "שיחממנו", "יקנחנו", "בסדינו", "רב", "אחא", "בר", "יוסף", "חש", "ביה", "עבד", "ליה", "רב", "כהנא", "ואיתסי"]
def paragraph4 : List String := ["ואי", "לא", "ליתי", "תלתא", "קפיזי", "תמרי", "פרסייתא", "ותלתא", "קפיזי", "דקירא", "דנישתרופי", "ותלתא", "קפיזי", "אהלא", "תולענא", "ולישלוקינהו", "בשיכרא", "ולישתי", "ואי", "לא", "ליתי", "עילא", "בר", "חמרא", "וליגלח", "מציעתא", "דרישא", "ולישביק", "ליה", "דמא", "מאפותיה", "ולותביה", "ארישיה", "וליזהר", "מעיניה", "דלא", "ליסמי", "להו", "ואי", "לא", "ליתי", "רישא", "דברחא", "דמנח", "בכיבשא", "ולישלוק", "בשיכרא", "ולישתי", "ואי", "לא", "ליתי", "דבר", "אחר", "חוטרנא", "וליקרעיה", "ולותביה", "אליביה", "ואי", "לא", "ליתי", "כרתי", "מכבתותא", "דמישרי"]
def paragraph5 : List String := ["ההוא", "טייעא", "דחש", "ביה", "אמר", "ליה", "לגינאי", "שקול", "גלימאי", "והב", "לי", "מישרא", "דכרתי", "יהיב", "ליה", "ואכלה", "א\"ל", "אושלן", "גלימיך", "ואיגני", "ביה", "קלי", "איכרך", "גנא", "ביה", "כד", "איחמם", "וקם", "נפל", "פורתא", "פורתא", "מיניה:"]
def paragraph6 : List String := ["לירקונא", "תרין", "בשיכרא", "ומיעקר", "ומי", "שרי", "והתניא", "מניין", "לסירוס", "באדם", "שהוא", "אסור", "ת\"ל", "(ויקרא", "כב,", "כד)", "ובארצכם", "לא", "תעשו", "בכם", "לא", "תעשו", "דברי", "ר'", "חנינא", "הני", "מילי", "היכא", "דקא", "מיכוין", "הכא", "מעצמו", "הוא", "דאמר", "ר'", "יוחנן", "הרוצה", "שיסרס", "תרנגול", "יטול", "כרבלתו", "ומסתרס", "מאליו", "והאמר", "רב", "אשי", "רמות", "רוחא", "הוא", "דנקיטא", "ליה", "אלא", "בסריס"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev forbiddenSterilizing (act intended : Bool) := act && intended

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 39).take 2 = ["יוחנן", "הרוצה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 4 = ["לירקונא", "תרין", "בשיכרא", "ומעיקר"]) ∧
    (forbiddenSterilizing a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 157).take 5 = ["מניין", "לסירוס", "באדם", "שהוא", "אסור"]) ∧
    (forbiddenSterilizing true i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.JaundiceCureAndSterility
