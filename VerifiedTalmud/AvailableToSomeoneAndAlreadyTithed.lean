import VerifiedTalmud.Catalog
/-! 127b:14, 127b:16. Compare testing only the current holder with allowing an eligible priest as well. Take the purity of the teruma as given. Use the exemption that Rabbi Abbahu reports from Reish Lakish for grain on stalks. Rav Pappa’s question to Abaye tests extension to the heap. The distinction matters only when one specific share remains missing. -/
namespace Talmud.AvailableToSomeoneAndAlreadyTithed
open Catalog

def paragraph14 : List String := ["מפנין", "תרומה", "טהורה", "וכו':", "פשיטא", "לא", "צריכא", "דמנחה", "ביד", "ישראל", "מהו", "דתימא", "כיון", "דלא", "חזיא", "ליה", "אסור", "קמ\"ל", "כיון", "דחזיא", "לכהן", "שפיר", "דמי:"]
def paragraph16 : List String := ["ומעשר", "ראשון", "שניטלה", "תרומתו", "וכו':", "פשיטא", "לא", "צריכא", "שהקדימו", "בשבולים", "ונטלה", "הימנו", "תרומת", "מעשר", "ולא", "נטלה", "הימנו", "תרומה", "גדולה"]
def context127bp17 : List String := ["וכי", "הא)", "דא\"ר", "אבהו", "אר\"ל", "מעשר", "ראשון", "שהקדימו", "בשבולין", "פטור", "מתרומה", "גדולה", "שנא'", "(במדבר", "יח,", "כו)", "והרמותם", "ממנו", "תרומת", "ה'", "מעשר", "מן", "המעשר", "מעשר", "מן", "המעשר", "אמרתי", "לך", "ולא", "תרומה", "גדולה", "ותרומת", "מעשר", "מן", "המעשר"]
def context127bp18 : List String := ["א\"ל", "רב", "פפא", "לאביי", "א\"ה", "אפי'", "הקדימו", "בכרי", "נמי", "ליפטר", "א\"ל", "עליך", "אמר", "קרא", "(במדבר", "יח,", "כט)", "מכל", "מתנותיכם", "תרימו", "וגו'"]
def words : List String := paragraph14 ++ paragraph16

def tithed (early titheShare greatShare : Bool) := titheShare && (early || greatShare)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((context127bp17.drop 2).take 2 = ["דא\"ר", "אבהו"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context127bp17.drop 4).take 1 = ["אר\"ל"]) else
  if p = «rav-pappa» then decide ((context127bp18.drop 1).take 2 = ["רב", "פפא"]) else
  if p = «abaye» then decide ((context127bp18.drop 3).take 1 = ["לאביי"]) else
  false

theorem differentHolder (holder priest : Bool) :
    ((words.drop 7).take 3 = ["דמנחה", "ביד", "ישראל"] ∧
     (words.drop 18).take 5 = ["כיון", "דחזיא", "לכהן", "שפיר", "דמי:"]) ∧
    ((holder || priest) ≠ holder ↔ holder = false ∧ priest = true) := by
  refine ⟨by decide, ?_⟩
  cases holder <;> cases priest <;> decide

theorem beforeTheHeap (t g : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (context127bp17.drop 5).take 7 = ["מעשר", "ראשון", "שהקדימו", "בשבולין", "פטור", "מתרומה", "גדולה"] ∧
     (context127bp18.drop 5).take 5 = ["אפי'", "הקדימו", "בכרי", "נמי", "ליפטר"] ∧
     (words.drop 31).take 11 = ["שהקדימו", "בשבולים", "ונטלה", "הימנו", "תרומת", "מעשר", "ולא", "נטלה", "הימנו", "תרומה", "גדולה"]) ∧
    (tithed true t g ≠ tithed false t g ↔ t = true ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases g <;> decide

end Talmud.AvailableToSomeoneAndAlreadyTithed
