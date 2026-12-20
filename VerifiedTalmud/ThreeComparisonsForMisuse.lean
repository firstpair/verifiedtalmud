import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.WhoAndWhatChanges
import VerifiedTalmud.LimitsOfTheTerumaAnalogy
/-! 19a:4–5, 19a:6, 19a:7, 19a:8, 19a:11. Reuse the three roles of the baraita. An earlier authorized anointing does not confer a personal exemption for subsequent misuse. Compare each role to the ordinary person. Contrast the ring with Rav Kahana’s question about the gold of Nun’s daughter-in-law. Rav Zevid allows for loss over time. A use classified by its lack of immediate wear only requires benefit, whatever the long-term loss. The axe falls in the wear class. Require impairment along with the benefit from splitting. With both values fixed the comparison isolates precisely the case of benefit without damage. Hold material loss fixed and distinguish beneficial consumption from mere destruction. Use the latter as an explicit exclusion, even if a use is alleged. The intact animal remains fit under the described use, like the gold cup. Treat loss in the blemished animal’s realizable value as relevant to the damage requirement. -/
namespace Talmud.ThreeComparisonsForMisuse
open Catalog

def paragraph4 : List String := ["אמר", "מר", "נפש", "אחד", "היחיד", "ואחד", "הנשיא", "ואחד", "המשוח", "במשמע", "שיכול", "מאי", "פשיטא", "נפש", "כתיב"]
def paragraph5 : List String := ["מהו", "דתימא", "אמר", "רחמנא", "(שמות", "ל,", "לג)", "ואשר", "יתן", "ממנו", "על", "זר", "והאי", "לאו", "זר", "הוא", "דהא", "אימשח", "בגוויה", "קמ\"ל"]
def paragraph6 : List String := ["ואקשה", "רחמנא", "לסוטה", "ולעבודת", "כוכבים", "ולתרומה", "לסוטה", "דאף", "על", "גב", "דלא", "פגם", "גבי", "הקדש", "נמי", "נתנה", "טבעת", "בידה", "מעלה"]
def paragraph7 : List String := ["כי", "אקשה", "רחמנא", "לעבודת", "כוכבים", "דעד", "דאית", "בה", "שינוי", "גבי", "הקדש", "נמי", "עד", "דביקע", "בקרדום", "ויפגם", "ופגום"]
def paragraph8 : List String := ["אקשה", "רחמנא", "לתרומה", "מה", "תרומה", "(ויקרא", "כב,", "יד)", "כי", "יאכל", "פרט", "למזיק", "גבי", "הקדש", "נמי", "כל", "דבר", "אכילה", "כי", "מזיק", "ליה", "פטור"]
def paragraph11 : List String := ["הנהנה", "מן", "החטאת", "וכו'", "מכדי", "אי", "בבהמה", "תמימה", "היינו", "כוס", "של", "זהב", "א\"ר", "פפא", "בבעלת", "מום", "עסקינן"]
def context19ap9 : List String := ["כיצד", "נתנה", "קטלא", "כו'", "אמר", "ליה", "רב", "כהנא", "לרב", "זביד", "ודהבא", "לאו", "בר", "איפגומי", "הוא", "והא", "דהבא", "דכלתיה", "דנון", "להיכא", "אזל"]
def context19ap10 : List String := ["אמר", "ליה", "דלמא", "דהבא", "דרמיין", "כלתיך", "הוא", "ועוד", "נהי", "דלא", "איכא", "נהנה", "ופגם", "לאלתר", "לעולם", "מי", "לא", "איכא", "פגימה"]
def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph11

open WhoAndWhatChanges LimitsOfTheTerumaAnalogy
def edible (uses destroysOnly : Bool) := uses && !destroysOnly
def impaired (blemish benefits loss : Bool) := permitTest blemish benefits loss

def inPassage (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((context19ap9.drop 6).take 2 = ["רב", "כהנא"]) else
  if p = «rav-zevid» then decide ((context19ap9.drop 8).take 2 = ["לרב", "זביד"]) else
  if p = «nun-meilah-gold» then decide ((context19ap9.drop 17).take 2 = ["דכלתיה", "דנון"]) else
  if p = «rav-pappa» then decide ((words.drop 106).take 3 = ["פפא", "בבעלת", "מום"]) else
  false

theorem inclusion (x : Actor) :
    ((words.drop 2).take 7 = ["נפש", "אחד", "היחיד", "ואחד", "הנשיא", "ואחד", "המשוח"] ∧
     (words.drop 27).take 8 = ["והאי", "לאו", "זר", "הוא", "דהא", "אימשח", "בגוויה", "קמ\"ל"]) ∧
    ((included x false = included .individual false) ∧ (included x true = included .individual true ↔ x = .individual)) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem ring (b laterLoss : Bool) :
    (inPassage «rav-kahana-unspecified-bavli» = true ∧
     inPassage «rav-zevid» = true ∧
     inPassage «nun-meilah-gold» = true ∧
     (context19ap10.drop 8).take 11 = ["נהי", "דלא", "איכא", "נהנה", "ופגם", "לאלתר", "לעולם", "מי", "לא", "איכא", "פגימה"] ∧
     (words.drop 41).take 6 = ["לסוטה", "דאף", "על", "גב", "דלא", "פגם"] ∧
     (words.drop 50).take 4 = ["נתנה", "טבעת", "בידה", "מעלה"]) ∧
    (permitTest false b laterLoss = b ∧ (permitTest false b laterLoss ≠ permitTest true b false ↔ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases laterLoss <;> decide

theorem axe (b d : Bool) :
    ((words.drop 57).take 6 = ["לעבודת", "כוכבים", "דעד", "דאית", "בה", "שינוי"] ∧
     (words.drop 66).take 5 = ["עד", "דביקע", "בקרדום", "ויפגם", "ופגום"]) ∧
    (permitTest false b d ≠ permitTest true b d ↔ b = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> decide

theorem food (u : Bool) :
    ((words.drop 79).take 4 = ["כי", "יאכל", "פרט", "למזיק"] ∧
     (words.drop 86).take 7 = ["כל", "דבר", "אכילה", "כי", "מזיק", "ליה", "פטור"]) ∧
    (edible u true = false ∧ (edible u false ≠ edible u true ↔ u = true)) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem animal (b d : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 98).take 7 = ["אי", "בבהמה", "תמימה", "היינו", "כוס", "של", "זהב"] ∧
     (words.drop 107).take 3 = ["בבעלת", "מום", "עסקינן"]) ∧
    (impaired false b d ≠ impaired true b d ↔ b = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> decide

end Talmud.ThreeComparisonsForMisuse
