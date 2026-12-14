import VerifiedTalmud.Catalog
/-! 14b:5–6. Record the report stated in the paragraph, in the direction stated. Rabbi Yehoshua expounds and his companion carries the account. The model stores only the report. -/
namespace Talmud.ChariotReportToYohanan
open Catalog

def paragraph5 : List String := ["וכשנאמרו", "הדברים", "לפני", "ר'", "יהושע", "היה", "הוא", "ורבי", "יוסי", "הכהן", "מהלכים", "בדרך", "אמרו", "אף", "אנו", "נדרוש", "במעשה", "מרכבה", "פתח", "רבי", "יהושע", "ודרש", "ואותו", "היום", "תקופת", "תמוז", "היה", "נתקשרו", "שמים", "בעבים", "ונראה", "כמין", "קשת", "בענן", "והיו", "מלאכי", "השרת", "מתקבצין", "ובאין", "לשמוע", "כבני", "אדם", "שמתקבצין", "ובאין", "לראות", "במזמוטי", "חתן", "וכלה"]
def paragraph6 : List String := ["הלך", "רבי", "יוסי", "הכהן", "וסיפר", "דברים", "לפני", "רבן", "יוחנן", "בן", "זכאי", "ואמר", "אשריכם", "ואשרי", "יולדתכם", "אשרי", "עיני", "שכך", "ראו", "ואף", "אני", "ואתם", "בחלומי", "מסובין", "היינו", "על", "הר", "סיני", "ונתנה", "עלינו", "בת", "קול", "מן", "השמים", "עלו", "לכאן", "עלו", "לכאן", "טרקלין", "גדולים", "ומצעות", "נאות", "מוצעות", "לכם", "אתם", "ותלמידיכם", "ותלמידי", "תלמידיכם", "מזומנין", "לכת", "שלישית"]

def words : List String := paragraph5 ++ paragraph6
abbrev reportedTo (p : Person) : Option Person := if p = «rabbi-yose-hakohen» then some «rabban-yochanan-b-zakkai» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 18).take 3 = ["פתח", "רבי", "יהושע"]) else
  if p = «rabbi-yose-hakohen» then decide ((words.drop 8).take 2 = ["יוסי", "הכהן"]) else
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 56).take 3 = ["יוחנן", "בן", "זכאי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-yose-hakohen» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 48).take 11 = ["הלך", "רבי", "יוסי", "הכהן", "וסיפר", "דברים", "לפני", "רבן", "יוחנן", "בן", "זכאי"]) ∧
    (reportedTo «rabbi-yose-hakohen» = some «rabban-yochanan-b-zakkai») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-yose-hakohen» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 18).take 4 = ["פתח", "רבי", "יהושע", "ודרש"]) ∧
    (reportedTo «rabbi-yehoshua-b-hananyah» = none ∧ reportedTo «rabbi-yose-hakohen» ≠ reportedTo «rabbi-yehoshua-b-hananyah») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChariotReportToYohanan
