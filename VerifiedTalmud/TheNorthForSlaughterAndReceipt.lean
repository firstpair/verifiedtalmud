import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 48b:24. Following the discussion of Rabbi Aḥiyya, require the animal, receipt and collector to be in the north. Adding a northern position for the slaughterer himself would impose one further restriction. Rav Adda bar Ahava or, in the alternate report, Rabba bar Sheila uses the sin offering as comparison. Ravina formulates the difficulty in making a derived case stricter. Test the difference with the same location in both cases. -/
namespace Talmud.TheNorthForSlaughterAndReceipt
open Catalog

def words : List String := ["אשכחן", "שחיטה", "בעולה", "למצוה", "קבלה", "נמי", "למצוה", "אשכחן", "שחיטה", "וקבלה", "לעכב", "מנלן"]
def context48bp13 : List String := ["שוחט", "מדרבי", "אחיא", "נפקא", "דתניא", "ר'", "אחיא", "אומר", "(ויקרא", "א,", "יא)", "ושחט", "אותו", "על", "ירך", "המזבח", "צפונה", "מה", "תלמוד", "לומר"]
def context48bp25 : List String := ["אמר", "רב", "אדא", "בר", "אהבה", "ואיתימא", "רבה", "בר", "שילא", "ק\"ו", "ומה", "חטאת", "הבאה", "מכח", "עולה", "מעכבת", "עולה", "שבאה", "חטאת", "מכחה", "אינו", "דין", "שמעכבת"]
def context48bp27 : List String := ["אמר", "רבינא", "הא", "קשיא", "ליה", "לרב", "אדא", "בר", "אהבה", "כלום", "מצינו", "טפל", "חמור", "מן", "העיקר"]
def context48bp22 : List String := ["לעולם", "כדאמרן", "מעיקרא", "אותו", "בצפון", "ואין", "שוחט", "בצפון", "ודקשיא", "לך", "מדרבי", "אחיא", "נפקא", "לן", "לאו", "למעוטי", "שוחט", "בצפון", "אלא", "אין", "שוחט", "בצפון", "אבל", "מקבל", "בצפון"]


def requirement (act collection collector : Bool) := act && collection && collector
def invalid (north mandatory : Bool) := mandatory && !north

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ahiyya-zevachim» then decide ((context48bp13.drop 6).take 2 = ["אחיא", "אומר"]) else
  if p = «rav-adda-bar-ahava-unspecified» then decide ((context48bp25.drop 1).take 4 = ["רב", "אדא", "בר", "אהבה"]) else
  if p = «rabba-bar-sheila» then decide ((context48bp25.drop 6).take 3 = ["רבה", "בר", "שילא"]) else
  if p = «ravina-(i)» then decide ((context48bp27.drop 1).take 1 = ["רבינא"]) else
  false

theorem sitesAndPeople (a r c s : Bool) :
    (inPassage «rabbi-ahiyya-zevachim» = true ∧
     (context48bp22.drop 19).take 6 = ["אין", "שוחט", "בצפון", "אבל", "מקבל", "בצפון"] ∧
     (words.drop 0).take 7 = ["אשכחן", "שחיטה", "בעולה", "למצוה", "קבלה", "נמי", "למצוה"]) ∧
    (requirement a r c ≠ (requirement a r c && s) ↔ a = true ∧ r = true ∧ c = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> cases c <;> cases s <;> decide

theorem prescriptionOrCondition (n : Bool) :
    (inPassage «rav-adda-bar-ahava-unspecified» = true ∧
     inPassage «rabba-bar-sheila» = true ∧
     inPassage «ravina-(i)» = true ∧
     (context48bp27.drop 9).take 6 = ["כלום", "מצינו", "טפל", "חמור", "מן", "העיקר"] ∧
     (words.drop 7).take 5 = ["אשכחן", "שחיטה", "וקבלה", "לעכב", "מנלן"]) ∧
    (invalid n true ≠ invalid n false ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.TheNorthForSlaughterAndReceipt
