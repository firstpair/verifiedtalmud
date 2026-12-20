import VerifiedTalmud.Catalog
/-! 102a:1. Rav Naḥman bar Yitzḥak answers the objection to Rav Ḥisda by distinguishing Rabbi Yehuda’s requirement from the first view. Compare the blessing on leaving and the blessing on return for the group going to pray or study. Across the two readings a retained member prevents both new requirements. If they are required, the obligations on departure and on return change together. -/
namespace Talmud.AnUnbrokenCompanyAtTheMeal
open Catalog

def words : List String := ["מאן", "תנא", "עקירות"]
def context101bp10 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק"]
def context101bp9 : List String := ["אבל", "לא", "הניחו", "שם", "זקן", "או", "חולה", "כשהן", "יוצאין", "טעונין", "ברכה", "למפרע", "וכשהן", "חוזרין", "טעונין", "ברכה", "לכתחלה", "קשיא", "לרב", "חסדא"]
def context102ap2 : List String := ["רבי", "יהודה", "דתניא", "חברים", "שהיו", "מסובין", "ועקרו", "רגליהם", "לילך", "לבית", "הכנסת", "או", "לבית", "המדרש", "כשהן", "יוצאין", "אין", "טעונין", "ברכה", "למפרע", "וכשהן", "חוזרין", "אין", "טעונין", "ברכה", "לכתחלה", "אמר", "רבי", "יהודה", "במה", "דברים", "אמורים", "בזמן", "שהניחו.", "שם", "מקצת", "חברים", "אבל", "לא", "הניחו", "שם", "מקצת", "חברים", "כשהן", "יוצאין", "טעונין", "ברכה", "למפרע", "וכשהן", "חוזרין", "טעונין", "ברכה", "לכתחלה"]


def renew (requireAnchor remains : Bool) :=
  (requireAnchor && !remains, requireAnchor && !remains)

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((context101bp10.drop 0).take 5 = ["אמר", "רב", "נחמן", "בר", "יצחק"]) else
  if p = «rav-chisda» then decide ((context101bp9.drop 17).take 3 = ["קשיא", "לרב", "חסדא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context102ap2.drop 0).take 2 = ["רבי", "יהודה"]) else
  false

theorem attribution (r : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context102ap2.drop 37).take 6 = ["אבל", "לא", "הניחו", "שם", "מקצת", "חברים"] ∧
     (words.drop 0).take 3 = ["מאן", "תנא", "עקירות"]) ∧
    (renew true r ≠ renew false r ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem pairedBlessings (a r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context102ap2.drop 37).take 6 = ["אבל", "לא", "הניחו", "שם", "מקצת", "חברים"] ∧
     (words.drop 1).take 2 = ["תנא", "עקירות"]) ∧
    ((renew a r).1 = (renew a r).2 ∧ (renew a true).1 = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

end Talmud.AnUnbrokenCompanyAtTheMeal
