import VerifiedTalmud.Catalog
/-! 90a:4, 90a:7. Under the answer to the objection, keep the first payment effective for betrothal. On the reading attributed to Rava or given anonymously, Rav Aḥa distinguishes the Sages from Sumkhos in Rabbi Meir’s name by extending the further payment to inadvertence. Follow Rabbi Yosei bar Ḥanina in recording the owners’ atonement first and permission to eat the meat second. Deliberate sprinkling separates these consequences. -/
namespace Talmud.SecondPaymentAndAcceptedAtonement
open Catalog

def paragraph4 : List String := ["והא", "הכא", "דמדאורייתא", "תשלומי", "מעליא", "הוי", "דאי", "מקדש", "בהו", "כהן", "אשה", "תפסו", "לה", "קידושי", "ואמור", "רבנן", "אין", "תשלומיו", "תשלומין", "וקשרינן", "אשת", "איש", "לעלמא"]
def paragraph7 : List String := ["תא", "שמע", "דם", "שנטמא", "וזרקו", "בשוגג", "הורצה", "במזיד", "לא", "הורצה"]
def context90ap3 : List String := ["ואמר", "רבא", "ואמרי", "לה", "כדי", "חסורי", "מיחסרא", "והכי", "קתני", "אכל", "תרומה", "טמאה", "משלם", "כל", "דהו", "אכל", "תרומה", "טהורה", "משלם", "חולין", "טהורין", "שילם", "חולין", "טמאים", "סומכוס", "אומר", "משום", "ר'", "מאיר", "בשוגג", "תשלומיו", "תשלומין", "במזיד", "אין", "תשלומיו", "תשלומין", "וחכ\"א", "בין", "בשוגג", "בין", "במזיד", "תשלומיו", "תשלומין", "וחוזר", "ומשלם", "חולין", "טהורין"]
def context90ap6 : List String := ["אמר", "רב", "אחא", "בריה", "דרב", "איקא", "קנסו", "שוגג", "אטו", "מזיד", "איכא", "בינייהו"]
def context90ap9 : List String := ["אמר", "רבי", "יוסי", "בר", "חנינא", "מאי", "לא", "הורצה", "דקאמר", "להתיר", "בשר", "באכילה", "אבל", "בעלים", "נתכפרו", "בו"]
def context90ap5 : List String := ["מאי", "אין", "תשלומיו", "תשלומין", "דקאמר", "רבי", "מאיר", "דבעי", "למיהדר", "שלומי", "חולין", "טהורין", "אי", "הכי", "סומכוס", "היינו", "רבנן"]
def words : List String := paragraph4 ++ paragraph7

def payAgain (willful extendPenalty : Bool) := willful || extendPenalty
def verdict (willful : Bool) := (true, !willful)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context90ap3.drop 0).take 2 = ["ואמר", "רבא"]) else
  if p = «sumkhos» then decide ((context90ap3.drop 24).take 2 = ["סומכוס", "אומר"]) else
  if p = «rabbi-meir» then decide ((context90ap3.drop 28).take 2 = ["מאיר", "בשוגג"]) else
  if p = «rav-aha-b-rav-iqa» then decide ((context90ap6.drop 0).take 6 = ["אמר", "רב", "אחא", "בריה", "דרב", "איקא"]) else
  if p = «rabbi-yose-b-chanina» then decide ((context90ap9.drop 0).take 5 = ["אמר", "רבי", "יוסי", "בר", "חנינא"]) else
  false

theorem secondPayment (w : Bool) :
    (inPassage «rava» = true ∧
     inPassage «sumkhos» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rav-aha-b-rav-iqa» = true ∧
     (context90ap5.drop 7).take 5 = ["דבעי", "למיהדר", "שלומי", "חולין", "טהורין"] ∧
     (words.drop 6).take 8 = ["דאי", "מקדש", "בהו", "כהן", "אשה", "תפסו", "לה", "קידושי"]) ∧
    (payAgain w true ≠ payAgain w false ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem twoResults (w : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (context90ap9.drop 12).take 4 = ["אבל", "בעלים", "נתכפרו", "בו"] ∧
     (words.drop 25).take 8 = ["דם", "שנטמא", "וזרקו", "בשוגג", "הורצה", "במזיד", "לא", "הורצה"]) ∧
    ((verdict w).1 ≠ (verdict w).2 ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.SecondPaymentAndAcceptedAtonement
