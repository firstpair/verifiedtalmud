import VerifiedTalmud.Catalog
/-! 115a:5–6, 115a:7, 115a:8. In the reading following the guarantor rule, distinguish releasing money owed from bringing friends to seek reconciliation over words. Exactly one response is selected by the monetary condition. For the listed fees the exception depends on their remaining service debts. Recasting them as a loan restores the ordinary restriction on entering the debtor’s house. Rabbi Yehuda’s rule agrees with the mishna in protecting both. Rabbi Shimon’s concern about repeated returns and reputation protects the poor widow, yielding a difference only for the wealthy widow. -/
namespace Talmud.GuarantorsWagesAndWidows
open Catalog

def paragraph5 : List String := ["ואומר", "(משלי", "ו,", "א)", "בני", "אם", "ערבת", "לרעך", "תקעת", "לזר", "כפיך", "נוקשת", "באמרי", "פיך", "נלכדת", "באמרי", "פיך", "עשה", "זאת", "אפוא", "בני", "והנצל", "כי", "באת", "בכף", "רעך", "לך", "התרפס", "ורהב", "רעיך"]
def paragraph6 : List String := ["אם", "ממון", "יש", "לו", "בידך", "התר", "לו", "פיסת", "יד", "ואם", "לאו", "הרבה", "עליו", "רעים"]
def paragraph7 : List String := ["לצד", "שני", "לביתו", "אי", "אתה", "נכנס", "אבל", "אתה", "נכנס", "לשכר", "כתף", "לשכר", "חמר", "לשכר", "פונדק", "לשכר", "דיוקנאות", "יכול", "אפילו", "זקפן", "עליו", "במלוה", "ת\"ל", "משאת", "מאומה:"]
def paragraph8 : List String := ["מתני'", "אלמנה", "בין", "שהיא", "ענייה", "בין", "שהיא", "עשירה", "אין", "ממשכנין", "אותה", "שנאמר", "(דברים", "כד,", "יז)", "לא", "תחבול", "בגד", "אלמנה:"]
def context115ap9 : List String := ["גמ'", "ת\"ר", "אלמנה", "בין", "שהיא", "ענייה", "בין", "שהיא", "עשירה", "אין", "ממשכנין", "אותה", "דברי", "ר'", "יהודה"]
def context115ap10 : List String := ["ר\"ש", "אומר", "עשירה", "ממשכנין", "אותה", "ענייה", "אין", "ממשכנין", "אותה", "שאתה", "חייב", "להחזיר", "לה", "ואתה", "משיאה", "שם", "רע", "בשכנותיה"]
def context115ap4 : List String := ["ת\"ר", "(דברים", "כד,", "י)", "לא", "תבא", "אל", "ביתו", "לעבוט", "עבוטו", "לביתו", "אי", "אתה", "נכנס", "אבל", "אתה", "נכנס", "לביתו", "של", "ערב", "וכן", "הוא", "אומר", "(משלי", "כ,", "טז)", "לקח", "בגדו", "כי", "ערב", "זר", "וגו'"]
def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8

def response (monetary : Bool) := (monetary, !monetary)
def serviceException (wages converted : Bool) := wages && !converted
def widowPledge (allowWealthy poor : Bool) := allowWealthy && !poor

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context115ap9.drop 12).take 3 = ["דברי", "ר'", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((context115ap10.drop 0).take 2 = ["ר\"ש", "אומר"]) else
  false

theorem twoResponses (owes : Bool) :
    ((context115ap4.drop 14).take 6 = ["אבל", "אתה", "נכנס", "לביתו", "של", "ערב"] ∧
     (words.drop 4).take 4 = ["בני", "אם", "ערבת", "לרעך"] ∧
     (words.drop 30).take 14 = ["אם", "ממון", "יש", "לו", "בידך", "התר", "לו", "פיסת", "יד", "ואם", "לאו", "הרבה", "עליו", "רעים"]) ∧
    ((response owes).1 ≠ (response owes).2 ∧ (response owes).1 = owes) := by
  refine ⟨by decide, ?_⟩
  cases owes <;> decide

theorem conversion (fee : Bool) :
    ((words.drop 50).take 7 = ["אבל", "אתה", "נכנס", "לשכר", "כתף", "לשכר", "חמר"] ∧
     (words.drop 61).take 5 = ["יכול", "אפילו", "זקפן", "עליו", "במלוה"]) ∧
    (serviceException fee true = false ∧ serviceException fee false = fee) := by
  refine ⟨by decide, ?_⟩
  cases fee <;> decide

theorem widow (poor : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 70).take 10 = ["אלמנה", "בין", "שהיא", "ענייה", "בין", "שהיא", "עשירה", "אין", "ממשכנין", "אותה"]) ∧
    (widowPledge false poor ≠ widowPledge true poor ↔ poor = false) := by
  refine ⟨by decide, ?_⟩
  cases poor <;> decide

end Talmud.GuarantorsWagesAndWidows
