import VerifiedTalmud.Catalog
/-! 116b:16. Rav Naḥman bar Yitzḥak accepts two readings of the term. With no special identification by the robber, the general calamity condition controls replacement under either spelling. Rav Naḥman invokes the mishna where a person identifies the field to the seizers. Model this act as a separate cause for replacement even when other fields are also shown. -/
namespace Talmud.ASeizedFieldAndTheRobbersPart
open Catalog

def words : List String := ["מתני׳", "הגוזל", "שדה", "מחבירו", "ונטלוה", "מסיקין", "אם", "מכת", "מדינה", "היא", "אומר", "לו", "הרי", "שלך", "לפניך", "אם", "מחמת", "הגזלן", "חייב", "להעמיד", "לו", "שדה", "אחר:"]
def context116bp17 : List String := ["גמ׳", "אמר", "רב", "נחמן", "בר", "יצחק", "מאן", "דתני", "מסיקין", "לא", "משתבש", "ומאן", "דתני", "מציקין", "לא", "משתבש", "מאן", "דתני", "מציקין", "לא", "משתבש", "דכתיב", "(דברים", "כח,", "נג)", "במצור", "ובמצוק"]
def context116bp21 : List String := ["ההוא", "גברא", "דאחוי", "אכריא", "דחטי", "דבי", "ריש", "גלותא", "אתא", "לקמיה", "דרב", "נחמן", "חייביה", "רב", "נחמן", "לשלומי", "יתיב", "רב", "יוסף", "אחוריה", "דרב", "הונא", "בר", "חייא", "ויתיב", "רב", "הונא", "בר", "חייא", "קמיה", "דרב", "נחמן", "א\"ל", "רב", "הונא", "בר", "חייא", "לרב", "נחמן", "דינא", "או", "קנסא"]
def context116bp20 : List String := ["לא", "צריכא", "דאחוי", "אחוויי", "לישנא", "אחרינא", "הב\"ע", "כגון", "דאנסוה", "עכו\"ם", "ואמרי", "ליה", "אחויי", "ארעתיה", "ואחוי", "ההוא", "בהדייהו"]
def context116bp22 : List String := ["א\"ל", "מתניתין", "היא", "דתנן", "אם", "מחמת", "הגזלן", "חייב", "להעמיד", "לו", "שדה", "ואוקימנא", "דאחוי", "אחוויי", "בתר", "דנפק", "א\"ל", "רב", "יוסף", "לרב", "הונא", "בר", "חייא", "מאי", "נפקא", "לך", "מיניה"]


def substituteField (regional singledOut : Bool) := !regional || singledOut
def underReading (_spelling regional singledOut : Bool) := substituteField regional singledOut

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((context116bp17.drop 1).take 5 = ["אמר", "רב", "נחמן", "בר", "יצחק"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context116bp21.drop 8).take 4 = ["אתא", "לקמיה", "דרב", "נחמן"]) else
  false

theorem calamity (general : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 4).take 11 = ["ונטלוה", "מסיקין", "אם", "מכת", "מדינה", "היא", "אומר", "לו", "הרי", "שלך", "לפניך"]) ∧
    (underReading true general false = underReading false general false ∧ (underReading true general false = false ↔ general = true)) := by
  refine ⟨by decide, ?_⟩
  cases general <;> decide

theorem pointing (general : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (context116bp20.drop 14).take 3 = ["ואחוי", "ההוא", "בהדייהו"] ∧
     (context116bp22.drop 0).take 3 = ["א\"ל", "מתניתין", "היא"] ∧
     (words.drop 15).take 8 = ["אם", "מחמת", "הגזלן", "חייב", "להעמיד", "לו", "שדה", "אחר:"]) ∧
    (substituteField general true = true ∧ (substituteField general true ≠ substituteField general false ↔ general = true)) := by
  refine ⟨by decide, ?_⟩
  cases general <;> decide

end Talmud.ASeizedFieldAndTheRobbersPart
