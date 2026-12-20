import VerifiedTalmud.Catalog
/-! 65a:11, 65a:16, 65a:17. Keep the husband’s two clauses distinct. In the subsequent explanation Rabbi Elazar also uses the informative reading when considering the wife’s direction. Only delivery elsewhere distinguishes the tests. The timing question presupposes the agent can take the bill before the named place is reached. A two-stage test distinguishes this possibility from treating every taking as immediately effective. Allow taking wherever the husband is found, with the condition of arrival preserved for legal effect. The continuation makes reaching Mata Meḥasya the decisive remaining event for a bill already taken. -/
namespace Talmud.TheLocationOfReceipt
open Catalog

def paragraph11 : List String := ["האומר", "תן", "גט", "זה", "לאשתי", "במקום", "פלוני", "ונתנו", "לה", "במקום", "אחר", "פסול", "הרי", "היא", "במקום", "פלוני", "ונתנו", "לה", "במקום", "אחר", "כשר"]
def paragraph16 : List String := ["גמ׳", "וגיטא", "מיהא", "הוי", "והאמרת", "רישא", "לא", "הוי", "גיטא"]
def paragraph17 : List String := ["לא", "צריכא", "דאמרה", "ליה", "התקבל", "לי", "גיטא", "במתא", "מחסיא", "וזימנין", "דמשכחת", "ליה", "בבבל", "וה\"ק", "ליה", "משקל", "כל", "היכא", "דמשכחת", "ליה", "שקליה", "מיניה"]
def context65ap12 : List String := ["האשה", "שאמרה", "התקבל", "לי", "גיטי", "במקום", "פלוני", "וקיבלו", "לה", "במקום", "אחר", "פסול", "ר'", "אלעזר", "מכשיר", "הבא", "לי", "גיטי", "ממקום", "פלוני", "והביאו", "לה", "ממקום", "אחר", "כשר:"]
def context65ap14 : List String := ["איהו", "דמדעתיה", "מגרש", "קפיד", "איהי", "דבעל", "כרחה", "מתגרשת", "מראה", "מקום", "היא", "לו:"]
def context65ap15 : List String := ["מתני׳", "הבא", "לי", "גיטי", "אוכלת", "בתרומה", "עד", "שיגיע", "גט", "לידה", "התקבל", "לי", "גיטי", "אסורה", "לאכול", "בתרומה", "מיד", "התקבל", "לי", "גיטי", "במקום", "פלוני", "אוכלת", "בתרומה", "עד", "שיגיע", "גט", "לאותו", "מקום", "ר\"א", "אוסר", "מיד:"]
def context65bp1 : List String := ["גיטא", "לא", "הוי", "עד", "דמטית", "למתא", "מחסיא:"]
def words : List String := paragraph11 ++ paragraph16 ++ paragraph17

def authorized (directive there : Bool) := !directive || there
def effective (taken reached : Bool) := taken && reached

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((context65ap12.drop 13).take 2 = ["אלעזר", "מכשיר"]) else
  false

theorem place (there : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (context65ap14.drop 8).take 4 = ["מראה", "מקום", "היא", "לו:"] ∧
     (words.drop 5).take 7 = ["במקום", "פלוני", "ונתנו", "לה", "במקום", "אחר", "פסול"] ∧
     (words.drop 12).take 9 = ["הרי", "היא", "במקום", "פלוני", "ונתנו", "לה", "במקום", "אחר", "כשר"]) ∧
    (authorized true there ≠ authorized false there ↔ there = false) := by
  refine ⟨by decide, ?_⟩
  cases there <;> decide

theorem tension (t r : Bool) :
    ((context65ap15.drop 22).take 7 = ["אוכלת", "בתרומה", "עד", "שיגיע", "גט", "לאותו", "מקום"] ∧
     (words.drop 22).take 8 = ["וגיטא", "מיהא", "הוי", "והאמרת", "רישא", "לא", "הוי", "גיטא"]) ∧
    (effective t r ≠ t ↔ t = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases r <;> decide

theorem arrival (here arrived : Bool) :
    ((context65bp1.drop 3).take 4 = ["עד", "דמטית", "למתא", "מחסיא:"] ∧
     (words.drop 37).take 2 = ["במתא", "מחסיא"] ∧
     (words.drop 45).take 7 = ["משקל", "כל", "היכא", "דמשכחת", "ליה", "שקליה", "מיניה"]) ∧
    (authorized false here = true ∧ effective true arrived = arrived) := by
  refine ⟨by decide, ?_⟩
  cases here <;> cases arrived <;> decide

end Talmud.TheLocationOfReceipt
