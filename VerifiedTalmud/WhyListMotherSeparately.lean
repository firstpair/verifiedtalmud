import VerifiedTalmud.Catalog
/-! 10a:7. Rav Ashi reads Rabbi Yehuda HaNasi’s response through the next mishna. Restrict attention to a mother who was or was not married to the father. The overlap is complete in the first case. Apply the premise that the two headings must add different cases. The supplied example is the mother who was assaulted by the father and was not his wife. The next line attributes the further restriction to Rabbi Yehuda. -/
namespace Talmud.WhyListMotherSeparately
open Catalog

def words : List String := ["דקתני", "שש", "עריות", "חמורות", "מאלו", "מפני", "שהן", "נשואות", "לאחרים", "צרותיהן", "מותרות", "אמו", "ואשת", "אביו", "ואחות", "אביו", "מאי", "אמו", "אילימא", "נשואת", "אביו", "היינו", "אשת", "אביו"]
def context10ap5 : List String := ["רב", "אשי", "אמר", "לעולם", "לית", "ליה", "לרבי", "הני", "כללי", "ובפלוגתא", "קמיירי", "ומאי", "כמדומה", "אני", "שאין", "לו", "מוח", "בקדקדו", "דקאמר", "ליה"]
def context10ap6 : List String := ["ה\"ק", "ליה", "מ\"ט", "לא", "דייקת", "מתני'", "דמתני'", "ר'", "יהודה", "היא", "[דאסר", "באנוסת", "אביו]"]
def context10ap8 : List String := ["אלא", "לאו", "אנוסת", "אביו", "וקתני", "מפני", "שהן", "נשואות", "לאחרים", "לאחרים", "אין", "לאחין", "לא", "מאן", "שמעת", "ליה", "דאית", "ליה", "האי", "סברא", "ר'", "יהודה", "דאסר", "באנוסת", "אביו", "משום", "הכי", "לא", "תני", "ליה"]


def redundant (mother marriedFather : Bool) := mother && marriedFather

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context10ap5.drop 0).take 3 = ["רב", "אשי", "אמר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context10ap6.drop 8).take 2 = ["יהודה", "היא"]) else
  if p = «rabi» then decide ((context10ap5.drop 6).take 1 = ["לרבי"]) else
  false

theorem theOverlap (m w : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 11).take 5 = ["אמו", "ואשת", "אביו", "ואחות", "אביו"]) ∧
    (redundant m w ≠ m ↔ m = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases w <;> decide

theorem theRemainingCase (m w : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context10ap8.drop 0).take 4 = ["אלא", "לאו", "אנוסת", "אביו"] ∧
     (words.drop 18).take 6 = ["אילימא", "נשואת", "אביו", "היינו", "אשת", "אביו"]) ∧
    (m = true ∧ redundant m w = false ↔ m = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases w <;> decide

end Talmud.WhyListMotherSeparately
