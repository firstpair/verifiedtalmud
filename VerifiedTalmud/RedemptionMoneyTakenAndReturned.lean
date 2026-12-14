import VerifiedTalmud.Catalog
/-! 51b:4–6. The first flag says the father gave the money with full intent to transfer it, the second that the priest returned it as a gift. The baraita rules he has fulfilled the obligation, as was Rabbi Tarfon’s practice. Rabbi Ḥanina saw a man who gave only expecting the money back; without full intent the son is not redeemed, whether or not it was returned. He is taken as the catalog’s Rabbi Ḥanina bar Ḥama. -/
namespace Talmud.RedemptionMoneyTakenAndReturned
open Catalog

def paragraph4 : List String := ["לפיכך", "אם", "רצה", "הכהן", "ליתן", "לו", "במתנה", "רשאי:", "תנינא", "להא", "דת\"ר", "נתנו", "לעשרה", "כהנים", "בבת", "אחת", "יצא", "בזה", "אחר", "זה", "יצא", "נטלו", "והחזירו", "לו", "יצא"]
def paragraph5 : List String := ["וכך", "היה", "מנהגו", "של", "רבי", "טרפון", "שהיה", "נוטל", "ומחזיר", "וכששמעו", "חכמים", "בדבר", "אמרו", "קיים", "זה", "הלכה", "זו", "הלכה", "זו", "ותו", "לא", "אלא", "קיים", "זה", "אף", "הלכה", "זו"]
def paragraph6 : List String := ["רבי", "חנינא", "הוה", "רגיל", "ושקיל", "ומהדר", "חזייה", "לההוא", "גברא", "דהוה", "קא", "אזיל", "ואתי", "קמיה", "אמר", "ליה", "לא", "גמרת", "ויהיבת", "מידעם", "ביש", "הילכך", "אין", "בנו", "פדוי:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev redeemed (fullIntent returned : Bool) : Bool := fullIntent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 29).take 2 = ["רבי", "טרפון"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 52).take 3 = ["רבי", "חנינא", "הוה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 21).take 4 = ["נטלו", "והחזירו", "לו", "יצא"]) ∧
    (redeemed true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 73).take 4 = ["הילכך", "אין", "בנו", "פדוי:"]) ∧
    (redeemed false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RedemptionMoneyTakenAndReturned
