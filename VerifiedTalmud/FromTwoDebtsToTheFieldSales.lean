import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 91b:2. For two equal purchases the competing writs are the full debt and one purchase price. In both examples the ruling follows Rav Avira’s lower figure against Ravina’s. Scaling the purchases by ten scales either result by ten. Abaye distinguishes paying a parent’s debt as a duty from using the same fifty to redeem the parcel. On a hundred owed with land worth fifty, the second seizure depends on this designation. Rava distinguishes one’s own claim in the preceding case. In the field sold back by Shimon to Reuven, Rava treats the inherited debt of Ya’akov like a third party’s claim. Under that reading the difference from Reuven’s own debt matters exactly when the second sale is guaranteed. The later cues lead from deferred price and sale of all fields to intervention and challenges. Model the seller’s interest from either a warranty or possible grievance. The second ground adds a case precisely when no warranty was given. -/
namespace Talmud.FromTwoDebtsToTheFieldSales
open Catalog

def words : List String := ["(סימן", "אלף", "ומאה", "מצוה", "בכתובה", "יעקב", "זקף", "שדותיו", "בדברים", "עסיקין):"]
def context91bp8 : List String := ["רבינא", "אמר", "באלפא", "רב", "עוירא", "אמר", "בחמש", "מאה", "והלכתא", "בחמש", "מאה"]
def context91bp12 : List String := ["וטירפא", "בכמה", "כתבינן", "רבינא", "אמר", "במאה", "רב", "עוירא", "אמר", "בחמשין", "והלכתא", "בחמשין"]
def context91bp14 : List String := ["אתו", "לקמיה", "דאביי", "אמר", "להן", "מצוה", "על", "היתומים", "לפרוע", "חוב", "אביהן", "הני", "קמאי", "מצוה", "עבדיתו", "השתא", "כי", "טריף", "בדין", "קטריף"]
def context91bp15 : List String := ["ולא", "אמרן", "דלא", "אמרו", "ליה", "הני", "חמשין", "זוזי", "דמי", "דארעא", "קטינא", "אבל", "אמרו", "ליה", "הני", "חמשין", "זוזי", "דמי", "ארעא", "קטינא", "סלוקי", "סלקוה"]
def context91bp17 : List String := ["שכיבא", "אימיה", "ולא", "איערערא", "ואתא", "איהו", "וקא", "מערער", "סבר", "רמי", "בר", "חמא", "למימר", "איהו", "במקום", "אימיה", "קאי", "א\"ל", "רבא", "נהי", "דאחריות", "דידה", "לא", "קביל", "עליה", "אחריות", "דידיה", "מי", "לא", "קביל"]
def context91bp18 : List String := ["אמר", "רמי", "בר", "חמא", "ראובן", "שמכר", "שדה", "לשמעון", "שלא", "באחריות", "ואתא", "שמעון", "ומכרה", "לראובן", "באחריות"]
def context92ap3 : List String := ["ומודה", "רבא", "בראובן", "שירש", "שדה", "מיעקב", "ומכרה", "לשמעון", "שלא", "באחריות", "ואתא", "שמעון", "ומכרה", "לראובן", "באחריות", "ואתא", "בעל", "חוב", "דיעקב", "וקטריף", "ליה", "מיניה", "דינא", "הוא", "דאזיל", "שמעון", "ומפצי", "ליה", "מיניה"]
def context92ap4 : List String := ["מאי", "טעמא", "בעל", "חוב", "דיעקב", "כבעל", "חוב", "דעלמא", "דמי"]
def context92ap5 : List String := ["אמר", "רמי", "בר", "חמא", "ראובן", "שמכר", "שדה", "לשמעון", "באחריות", "וזקף", "עליו", "במלוה", "ומת", "ראובן", "ואתא", "בעל", "חוב", "דראובן", "וקטריף", "לה", "משמעון", "ופייסיה", "בזוזי"]
def context92ap8 : List String := ["אמר", "רבה", "ראובן", "שמכר", "כל", "שדותיו", "לשמעון", "וחזר", "שמעון", "ומכר", "שדה", "אחת", "ללוי", "ואתא", "בעל", "חוב", "דראובן", "רצה", "מזה", "גובה", "רצה", "מזה", "גובה"]
def context92bp2 : List String := ["אמר", "אביי", "ראובן", "שמכר", "שדה", "לשמעון", "באחריות", "ואתא", "בעל", "חוב", "דראובן", "וקטריף", "לה", "מיניה", "דינא", "הוא", "דאזיל", "ראובן", "ומפצי", "ליה", "ולא", "מצי", "אמר", "ליה", "לאו", "בעל", "דברים", "דידי", "את", "משום", "דאמר", "ליה", "דמפקת", "מיניה", "עלי", "הדר"]
def context92bp4 : List String := ["אמר", "אביי", "ראובן", "שמכר", "שדה", "לשמעון", "שלא", "באחריות", "ויצאו", "עליו"]
def context92ap2 : List String := ["א\"ל", "רבא", "נהי", "דאחריות", "דעלמא", "קביל", "עליה", "אחריות", "דנפשיה", "מי", "קביל", "עליה"]
def context92bp3 : List String := ["ואיכא", "דאמרי", "אפילו", "שלא", "באחריות", "נמי", "דאמר", "ליה", "לא", "ניחא", "לי", "דתהוי", "ליה", "לשמעון", "תרעומת", "עלי"]


def writ (useFace : Bool) (each : Nat) := if useFace then each + each else each
def exposed (landPaid : Bool) (debt payment value : Nat) :=
  if landPaid then 0 else min value (debt - payment)
def covered (ownDebt generalWarranty : Bool) := generalWarranty && !ownDebt

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((context91bp8.drop 0).take 3 = ["רבינא", "אמר", "באלפא"]) else
  if p = «rav-avira» then decide ((context91bp8.drop 3).take 5 = ["רב", "עוירא", "אמר", "בחמש", "מאה"]) else
  if p = «abaye» then decide ((context91bp14.drop 1).take 2 = ["לקמיה", "דאביי"]) else
  if p = «rava» then decide ((context91bp17.drop 17).take 2 = ["א\"ל", "רבא"]) else
  if p = «rami-b-hama» then decide ((context91bp18.drop 0).take 4 = ["אמר", "רמי", "בר", "חמא"]) else
  if p = «reuven-ketubot-field-example» then decide ((context91bp18.drop 4).take 3 = ["ראובן", "שמכר", "שדה"]) else
  if p = «shimon-ketubot-field-example» then decide ((context91bp18.drop 7).take 3 = ["לשמעון", "שלא", "באחריות"]) else
  if p = «yaakov-ketubot-field-example» then decide ((words.drop 5).take 1 = ["יעקב"]) else
  false

theorem scaled (u : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-avira» = true ∧
     (context91bp12.drop 3).take 9 = ["רבינא", "אמר", "במאה", "רב", "עוירא", "אמר", "בחמשין", "והלכתא", "בחמשין"] ∧
     (words.drop 1).take 2 = ["אלף", "ומאה"]) ∧
    (writ u 500 = 10 * writ u 50 ∧ writ false 500 = 500 ∧ writ false 50 = 50) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem specification :
    (inPassage «abaye» = true ∧
     (context91bp15.drop 17).take 5 = ["דמי", "ארעא", "קטינא", "סלוקי", "סלקוה"] ∧
     (words.drop 3).take 1 = ["מצוה"]) ∧
    (exposed false 100 50 50 = 50 ∧ exposed true 100 50 50 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem whoseDebt (g : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rami-b-hama» = true ∧
     inPassage «reuven-ketubot-field-example» = true ∧
     inPassage «shimon-ketubot-field-example» = true ∧
     inPassage «yaakov-ketubot-field-example» = true ∧
     (context92ap3.drop 0).take 6 = ["ומודה", "רבא", "בראובן", "שירש", "שדה", "מיעקב"] ∧
     (context92ap4.drop 2).take 7 = ["בעל", "חוב", "דיעקב", "כבעל", "חוב", "דעלמא", "דמי"] ∧
     (context92ap2.drop 7).take 5 = ["אחריות", "דנפשיה", "מי", "קביל", "עליה"] ∧
     (words.drop 4).take 2 = ["בכתובה", "יעקב"]) ∧
    (covered false g ≠ covered true g ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem laterCues (g complaint : Bool) :
    (inPassage «reuven-ketubot-field-example» = true ∧
     inPassage «shimon-ketubot-field-example» = true ∧
     (context92ap5.drop 9).take 3 = ["וזקף", "עליו", "במלוה"] ∧
     (context92ap8.drop 3).take 4 = ["שמכר", "כל", "שדותיו", "לשמעון"] ∧
     (context92bp2.drop 6).take 1 = ["באחריות"] ∧
     (context92bp4.drop 6).take 4 = ["שלא", "באחריות", "ויצאו", "עליו"] ∧
     (context92bp3.drop 6).take 10 = ["דאמר", "ליה", "לא", "ניחא", "לי", "דתהוי", "ליה", "לשמעון", "תרעומת", "עלי"] ∧
     (words.drop 6).take 4 = ["זקף", "שדותיו", "בדברים", "עסיקין):"]) ∧
    ((g || complaint) ≠ g ↔ g = false ∧ complaint = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases complaint <;> decide

end Talmud.FromTwoDebtsToTheFieldSales
