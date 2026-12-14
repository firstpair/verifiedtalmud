import VerifiedTalmud.Catalog
/-! 114a:4–6. The first flag says the minor acts on his father’s behalf, the second that the matter is only doubtfully tithed produce. Rabbi Yoḥanan limits the duty to a child acting for his father; a gentile acts for himself. The Rabbis were lenient for doubtfully tithed produce, so even fruit the child brings from there need not be taken from him. -/
namespace Talmud.ChildActingForHisFather
open Catalog

def paragraph4 : List String := ["א\"ר", "יוחנן", "בעושה", "על", "דעת", "אביו", "דכוותיה", "גבי", "עובד", "כוכבים", "דעושה", "על", "דעת", "ישראל", "מי", "שרי", "עובד", "כוכבים", "אדעתא", "דנפשיה", "עביד"]
def paragraph5 : List String := ["ת\"ש", "בן", "חבר", "שרגיל", "לילך", "אצל", "אבי", "אמו", "עם", "הארץ", "אין", "חוששין", "שמא", "יאכילנו", "דברים", "שאינם", "מתוקנים", "מצא", "בידו", "פירות", "אין", "זקוק", "לו", "אמר", "רבי", "יוחנן", "בדמאי", "הקילו"]
def paragraph6 : List String := ["אלא", "טעמא", "דדמאי", "הא", "ודאי", "בעא", "לעשורי", "והאמר", "ר'", "יוחנן", "בעושה", "על", "דעת", "אביו", "אלא", "רבי", "יוחנן", "ספוקי", "מספקא", "ליה", "קאי", "הכא", "מדחי", "קאי", "הכא", "מדחי"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev mustProtest (forFather doubtfulTithe : Bool) : Bool := forFather && !doubtfulTithe

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 6 = ["א\"ר", "יוחנן", "בעושה", "על", "דעת", "אביו"]) ∧
    (mustProtest true false = true ∧ mustProtest false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 44).take 5 = ["אמר", "רבי", "יוחנן", "בדמאי", "הקילו"]) ∧
    (mustProtest a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ChildActingForHisFather
