import VerifiedTalmud.Catalog
/-! 48a:1, 48a:5, 48a:6–7. For reciprocal vows, general public use does not need a transfer. A local share can be addressed by the assignment explained by Rav Sheshet. In Rabbi Yehuda’s report the ancestors’ earlier assignment to the Nasi already supplies the operative transfer. Use the stated necessary test only. A donor who withholds the recipient’s power to dedicate has not made the transfer needed for this solution. -/
namespace Talmud.TheNasiAndPowerToDedicate
open Catalog

def paragraph1 : List String := ["ואסורים", "בדבר", "של", "אותה", "העיר", "ואיזהו", "דבר", "של", "עולי", "בבל", "כגון", "הר", "הבית", "והעזרות", "והבור", "שבאמצע", "הדרך", "ואיזהו", "דבר", "של", "אותה", "העיר", "כגון", "הרחבה", "והמרחץ", "ובית", "הכנסת", "והתיבה", "והספרים", "והכותב", "חלקו", "לנשיא"]
def paragraph5 : List String := ["ר'", "יהודה", "אומר", "אין", "אנשי", "גליל", "צריכין", "לזכות", "שכבר", "כתבו", "אבותיהן", "על", "ידיהן:", "תניא", "ר'", "יהודה", "אומר", "אנשי", "גליל", "קנטרנין", "היו", "והיו", "נודרין", "הנאה", "זה", "מזה", "עמדו", "אבותיהם", "וכתבו", "חלקיהן", "לנשיא:"]
def paragraph6 : List String := ["מתני׳", "המודר", "הנאה", "מחבירו", "ואין", "לו", "מה", "יאכל", "נותנו", "לאחר", "לשום", "מתנה", "והלה", "מותר", "בה", "מעשה", "באחד", "בבית", "חורון", "שהיה", "אביו", "נודר", "הימנו", "הנאה", "והיה", "משיא", "את", "בנו", "ואמר", "לחברו", "חצר", "וסעודה", "נתונים", "הינן", "לפניך", "אלא", "כדי", "שיבא", "אבא", "ויאכל", "עמנו", "בסעודה"]
def paragraph7 : List String := ["אמר", "אם", "שלי", "הם", "הרי", "הם", "מוקדשין", "לשמים", "א\"ל", "נתתי", "לך", "את", "שלי", "שתקדישם", "לשמים", "אמר", "לו", "נתת", "לי", "את", "שלך", "אלא", "שתהא", "אתה", "ואביך", "אוכלין", "ושותין", "ומתרצין", "זה", "לזה", "ויהא", "עון", "תלוי", "בראשו", "אמרו", "חכמים", "כל", "מתנה", "שאינה", "שאם", "הקדישה", "תהא", "מקודשת", "אינה", "מתנה:"]

def words : List String := paragraph1 ++ paragraph5 ++ paragraph6 ++ paragraph7
def context47bp5 : List String := ["מתני׳", "הריני", "עליך", "חרם", "המודר", "אסור", "הרי", "את", "עלי", "חרם", "הנודר", "אסור", "הריני", "עליך", "ואת", "עלי", "שניהם", "אסורין", "ושניהם", "מותרין", "בדבר", "של", "עולי", "בבל"]
def context48ap3 : List String := ["גמ׳", "אמאי", "מיתסר", "אמר", "רב", "ששת", "הכי", "קתני", "ומה", "תקנתן", "יכתבו", "חלקן", "לנשיא"]
def context48ap5 : List String := ["ר'", "יהודה", "אומר", "אין", "אנשי", "גליל", "צריכין", "לזכות", "שכבר", "כתבו", "אבותיהן", "על", "ידיהן:", "תניא", "ר'", "יהודה", "אומר", "אנשי", "גליל", "קנטרנין", "היו", "והיו", "נודרין", "הנאה", "זה", "מזה", "עמדו", "אבותיהם", "וכתבו", "חלקיהן", "לנשיא:"]
def permitted (national assigned : Bool) := national || assigned
def gift (canDedicate : Bool) := canDedicate
def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((context48ap3.drop 3).take 3 = ["אמר", "רב", "ששת"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context48ap5.drop 13).take 4 = ["תניא", "ר'", "יהודה", "אומר"]) else
  false

theorem localShare (a : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 14).take 3 = ["והבור", "שבאמצע", "הדרך"] ∧
     (words.drop 22).take 3 = ["כגון", "הרחבה", "והמרחץ"]) ∧
    (((context47bp5.drop 18).take 6 = ["ושניהם", "מותרין", "בדבר", "של", "עולי", "בבל"]) ∧ (permitted true a = true ∧ permitted false a = a)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem galilee  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 58).take 5 = ["עמדו", "אבותיהם", "וכתבו", "חלקיהן", "לנשיא:"]) ∧
    (permitted false true = true ∧ permitted false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem bethHoron  :
    ((words.drop 71).take 4 = ["נותנו", "לאחר", "לשום", "מתנה"] ∧
     (words.drop 109).take 4 = ["הרי", "הם", "מוקדשין", "לשמים"] ∧
     (words.drop 148).take 2 = ["אינה", "מתנה:"]) ∧
    (gift false = false ∧ permitted false (gift false) = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheNasiAndPowerToDedicate
