import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PairedRains
open Catalog
set_option autoImplicit false

def saying (p : Person) (r f g : Prop) := (p=«rabbi-tanchum-b-chanilai» ∧ (r → f)) ∨ (p=«rabbi-tanhum-son-of-rav-hiyya-of-kefar-akko» ∧ (¬r → g))

def attribution3 : List String := ["אמר", "רב", "אושעיא", "גדול", "יום", "הגשמים", "שאפי'", "ישועה", "פרה", "ורבה", "בו", "שנאמר", "תפתח", "ארץ", "ויפרו", "ישע", "אמר", "רבי", "תנחום", "בר", "חנילאי", "אין", "הגשמים", "יורדים", "אלא", "א\"כ", "נמחלו", "עונותיהן", "של", "ישראל", "שנאמר", "(תהלים", "פה,", "ב)", "רצית", "ה'", "ארצך", "שבת", "שבות", "יעקב", "נשאת", "עון", "עמך", "כסית", "כל", "חטאתם", "סלה"]
def attribution4 : List String := ["א\"ל", "זעירי", "מדיהבת", "לרבינא", "אתון", "מהכא", "מתניתו", "לה", "אנן", "מהכא", "מתנינן", "לה", "(מלכים", "א", "ח,", "לד)", "ואתה", "תשמע", "השמים", "וסלחת", "לחטאת", "וגו'"]
def attribution5 : List String := ["אמר", "ר'", "תנחום", "בריה", "דרבי", "חייא", "איש", "כפר", "עכו", "אין", "הגשמים", "נעצרין", "אא\"כ", "נתחייבו", "שונאיהן", "של", "ישראל", "כליה", "שנאמר", "(איוב", "כד,", "יט)", "ציה", "גם", "חום", "יגזלו", "מימי", "שלג", "שאול", "חטאו", "א\"ל", "זעירי", "מדיהבת", "לרבינא", "אתון", "מהכא", "מתניתו", "לה", "אנן", "מהכא", "מתנינן", "לה", "(דברים", "יא,", "יז)", "ועצר", "את", "השמים", "ואבדתם", "מהרה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((attribution3.drop 2).take 1 = ["אושעיא"]) else
  if p = «jacob» then decide ((attribution3.drop 39).take 1 = ["יעקב"]) else
  if p = «zeiri-of-dihavat» then decide ((attribution4.drop 1).take 2 = ["זעירי", "מדיהבת"]) else
  if p = «ravina-unspecified» then decide ((attribution4.drop 3).take 1 = ["לרבינא"]) else
  if p = «book-of-job» then decide ((attribution5.drop 19).take 3 = ["(איוב", "כד,", "יט)"]) else
  false

theorem alternatives (r f g : Prop) (x : saying «rabbi-tanchum-b-chanilai» r f g) (y : saying «rabbi-tanhum-son-of-rav-hiyya-of-kefar-akko» r f g) : (participant «rabbi-oshaya» = true ∧
     participant «jacob» = true ∧
     participant «zeiri-of-dihavat» = true ∧
     participant «ravina-unspecified» = true ∧
     participant «book-of-job» = true) ∧
    (f ∨ g) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-tanchum-b-chanilai» ≠ «rabbi-tanhum-son-of-rav-hiyya-of-kefar-akko» := by decide
  unfold saying at *
  grind

theorem indeterminacy (f g : Prop) : (participant «rabbi-oshaya» = true ∧
     participant «jacob» = true ∧
     participant «zeiri-of-dihavat» = true ∧
     participant «ravina-unspecified» = true ∧
     participant «book-of-job» = true) ∧
    (((saying «rabbi-tanchum-b-chanilai» True f g ∧ saying «rabbi-tanhum-son-of-rav-hiyya-of-kefar-akko» True f g) ∧ (saying «rabbi-tanchum-b-chanilai» False f g ∧ saying «rabbi-tanhum-son-of-rav-hiyya-of-kefar-akko» False f g)) ↔ f ∧ g) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-tanchum-b-chanilai» ≠ «rabbi-tanhum-son-of-rav-hiyya-of-kefar-akko» := by decide
  unfold saying at *
  grind

end Talmud.PairedRains
