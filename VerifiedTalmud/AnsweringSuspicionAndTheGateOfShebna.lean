import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 26a:12, 26a:27. Rav Ḥiyya transmits Ulla’s reasoning for the suspicion raised in the Reish Lakish narrative. For one se’a of teruma count the total volume of the mixture that fails the hundred-to-one removal test and prompts the proposed sale. In the account interpreting Isaiah, Gabriel closes the gate behind Shebna. Compare willing and unwilling followers by observing arrival only. A closed gate makes the two intentions indistinguishable, so his report of desertion is not forced. -/
namespace Talmud.AnsweringSuspicionAndTheGateOfShebna
open Catalog

def paragraph12 : List String := ["מאי", "שנא", "כהן", "משום", "דחשידי", "אשביעית"]
def paragraph27 : List String := ["(ישעיהו", "כב,", "יח)", "צנוף", "יצנפך", "צנפה", "כדור", "אל", "ארץ", "רחבת", "ידים", "וגו'", "תנא", "הוא", "ביקש", "קלון", "בית", "אדניו", "לפיכך", "נהפך", "כבודו", "לקלון", "כי", "הוה", "נפיק", "איהו", "אתא", "גבריאל", "אחדיה", "לדשא", "באפי", "משרייתיה"]
def context26ap8 : List String := ["ר'", "חייא", "בר", "זרנוקי", "ור\"ש", "בן", "יהוצדק", "הוו", "קאזלי", "לעבר", "שנה", "בעסיא", "פגע", "בהו", "ריש", "לקיש", "איטפיל", "בהדייהו", "אמר", "איזיל", "איחזי", "היכי", "עבדי", "עובדא"]
def context26ap15 : List String := ["ואמר", "רב", "חייא", "משמיה", "דעולא", "זאת", "אומרת", "נחשדו", "כהנים", "אשביעית"]
def context26ap13 : List String := ["(דתנן)", "סאה", "תרומה", "שנפלה", "למאה", "סאין", "של", "שביעית", "תעלה", "פחות", "מיכן", "ירקבו"]
def context26ap22 : List String := ["כי", "אתא", "סנחריב", "וצר", "עלה", "דירושלים", "כתב", "שבנא", "פתקא", "שדא", "בגירא", "שבנא", "וסיעתו", "השלימו", "חזקיה", "וסיעתו", "לא", "השלימו", "שנאמר", "(תהלים", "יא,", "ב)", "כי", "הנה", "הרשעים", "ידרכון", "קשת", "כוננו", "חצם", "על", "יתר"]
def context26bp1 : List String := ["אמרו", "ליה", "משירייתך", "היכא", "אמר", "הדרו", "בי", "אמרו", "ליה", "אם", "כן", "אחוכי", "קא", "מחייכת", "בן", "נקבוהו", "בעקביו", "ותלאוהו", "בזנבי", "סוסיהם", "והיו", "מגררין", "אותו", "על", "הקוצים", "ועל", "הברקנין"]
def words : List String := paragraph12 ++ paragraph27

def removeOne (others : Nat) := decide (100 ≤ others)
def joined (willing closed : Bool) := willing && !closed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((context26ap8.drop 14).take 2 = ["ריש", "לקיש"]) else
  if p = «rav-hiyya-reporting-ulla-sabbatical» then decide ((context26ap15.drop 1).take 2 = ["רב", "חייא"]) else
  if p = «ulla» then decide ((context26ap15.drop 4).take 1 = ["דעולא"]) else
  if p = «shevna» then decide ((context26ap22.drop 6).take 2 = ["כתב", "שבנא"]) else
  if p = «gabriel» then decide ((words.drop 33).take 1 = ["גבריאל"]) else
  if p = «isaiah» then decide ((words.drop 6).take 3 = ["(ישעיהו", "כב,", "יח)"]) else
  false

theorem mixture (n : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-hiyya-reporting-ulla-sabbatical» = true ∧
     inPassage «ulla» = true ∧
     (context26ap13.drop 1).take 11 = ["סאה", "תרומה", "שנפלה", "למאה", "סאין", "של", "שביעית", "תעלה", "פחות", "מיכן", "ירקבו"] ∧
     (words.drop 0).take 6 = ["מאי", "שנא", "כהן", "משום", "דחשידי", "אשביעית"]) ∧
    (removeOne n = false ↔ n+1 ≤ 100) := by
  refine ⟨by decide, ?_⟩
  simp [removeOne] <;> omega

theorem missingFollowers (c : Bool) :
    (inPassage «shevna» = true ∧
     inPassage «gabriel» = true ∧
     inPassage «isaiah» = true ∧
     (context26bp1.drop 2).take 5 = ["משירייתך", "היכא", "אמר", "הדרו", "בי"] ∧
     (words.drop 28).take 10 = ["כי", "הוה", "נפיק", "איהו", "אתא", "גבריאל", "אחדיה", "לדשא", "באפי", "משרייתיה"]) ∧
    (joined true c = joined false c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.AnsweringSuspicionAndTheGateOfShebna
