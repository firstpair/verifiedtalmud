import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 136a:28. Rabbi Yosei of Neharbil confirms the earlier territorial comparison. In the exchange of Abaye and Rava the new test concerns growth. Distinguish wool alone from the purchase of the sheep with wool already on them. Use the next line assigning the mishna to another view. The inferred rule conflicts with exemption based on growth precisely for sheep purchased with the wool grown under exemption. -/
namespace Talmud.WoolGrownBeforeThePurchase
open Catalog

def words : List String := ["וכי", "תימא", "הכי", "נמי", "והתנן", "הלוקח", "גז", "צאן", "עובד", "כוכבים", "פטור", "מראשית", "הגז", "הא", "צאנו", "לגזוז", "חייב", "מתני'"]
def context136ap19 : List String := ["אמר", "ליה", "אביי", "אי", "מה", "תרומה", "טובלת", "אף", "ראשית", "הגז", "טובלת", "א\"ל", "אמר", "קרא", "(דברים", "יח,", "ד)", "וראשית", "גז", "צאנך", "תתן", "לו", "אין", "לך", "בו", "אלא", "מראשיתו", "ואילך"]
def context136ap18 : List String := ["מאי", "טעמא", "דר'", "אלעאי", "אמר", "רבא", "יליף", "נתינה", "נתינה", "מתרומה", "מה", "תרומה", "בארץ", "אין", "בחוצה", "לארץ", "לא", "אף", "ראשית", "הגז", "בארץ", "אין", "בחוצה", "לארץ", "לא"]
def context136bp1 : List String := ["דלא", "כר'", "אלעאי"]
def context136ap17 : List String := ["אי", "מה", "תרומה", "בארץ", "אין", "בחוצה", "לארץ", "לא", "אף", "מתנות", "בארץ", "אין", "בחוצה", "לארץ", "לא", "אמר", "רבי", "יוסי", "מנהרביל", "אין", "והתניא", "רבי", "אלעאי", "אומר", "מתנות", "אין", "נוהגין", "אלא", "בארץ", "וכן", "היה", "רבי", "אלעאי", "אומר", "ראשית", "הגז", "אין", "נוהג", "אלא", "בארץ"]
def context136ap26 : List String := ["אי", "מה", "תרומה", "גדל", "בחיוב", "חייב", "גדל", "בפטור", "פטור", "אף", "ראשית", "הגז", "נמי", "גדל", "בחיוב", "חייב", "בפטור", "פטור"]


def due (growthRule boughtSheep grewExempt : Bool) :=
  boughtSheep && !(growthRule && grewExempt)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context136ap19.drop 0).take 3 = ["אמר", "ליה", "אביי"]) else
  if p = «rava» then decide ((context136ap18.drop 4).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-ilai-(i)» then decide ((context136bp1.drop 1).take 2 = ["כר'", "אלעאי"]) else
  if p = «rabbi-yosei-of-neharbil» then decide ((context136ap17.drop 15).take 4 = ["אמר", "רבי", "יוסי", "מנהרביל"]) else
  false

theorem transaction (r g : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yosei-of-neharbil» = true ∧
     (context136ap26.drop 6).take 3 = ["גדל", "בפטור", "פטור"] ∧
     (words.drop 5).take 8 = ["הלוקח", "גז", "צאן", "עובד", "כוכבים", "פטור", "מראשית", "הגז"] ∧
     (words.drop 13).take 4 = ["הא", "צאנו", "לגזוז", "חייב"]) ∧
    (due r false g = false ∧ due false true g = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases g <;> decide

theorem disagreement (s g : Bool) :
    (inPassage «rabbi-ilai-(i)» = true ∧
     (context136ap26.drop 6).take 3 = ["גדל", "בפטור", "פטור"] ∧
     (words.drop 13).take 5 = ["הא", "צאנו", "לגזוז", "חייב", "מתני'"]) ∧
    (due false s g ≠ due true s g ↔ s = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases g <;> decide

end Talmud.WoolGrownBeforeThePurchase
