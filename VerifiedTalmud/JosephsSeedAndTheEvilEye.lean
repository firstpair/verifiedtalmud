import VerifiedTalmud.Catalog
/-! 55b:12. The first flag says he is of Joseph’s seed, the second that he is hidden from the eye as fish are by water. Declaring descent from Joseph removes the evil eye whatever else holds. “Let them multiply like fish”: water covers fish, so no evil eye rules them; covering alone protects, and without either protection the eye rules. -/
namespace Talmud.JosephsSeedAndTheEvilEye
open Catalog

def words : List String := ["פתח", "אידך", "ואמר", "האי", "מאן", "דעייל", "למתא", "ודחיל", "מעינא", "בישא", "לנקוט", "זקפא", "דידא", "דימיניה", "בידא", "דשמאליה", "וזקפא", "דידא", "דשמאליה", "בידא", "דימיניה", "ולימא", "הכי", "אנא", "פלוני", "בר", "פלוני", "מזרעא", "דיוסף", "קאתינא", "דלא", "שלטא", "ביה", "עינא", "בישא", "שנאמר", "(בראשית", "מט,", "כב)", "בן", "פורת", "יוסף", "בן", "פורת", "עלי", "עין", "וגו'", "אל", "תקרי", "עלי", "עין", "אלא", "עולי", "עין", "ר'", "יוסי", "בר'", "חנינא", "אמר", "מהכא", "(בראשית", "מח,", "טז)", "וידגו", "לרוב", "בקרב", "הארץ", "מה", "דגים", "שבים", "מים", "מכסים", "עליהם", "ואין", "עין", "רעה", "שולטת", "בהם", "אף", "זרעו", "של", "יוסף", "אין", "עין", "רעה", "שולטת", "בהם", "ואי", "דחיל", "מעינא", "בישא", "דיליה", "ליחזי", "אטרפא", "דנחיריה", "דשמאליה"]

abbrev eyeRules (josephsSeed covered : Bool) : Bool := !(josephsSeed || covered)

def inPassage (p : Person) : Bool :=
  if p = «joseph» then decide ((words.drop 27).take 2 = ["מזרעא", "דיוסף"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 54).take 4 = ["ר'", "יוסי", "בר'", "חנינא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «joseph» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 27).take 8 = ["מזרעא", "דיוסף", "קאתינא", "דלא", "שלטא", "ביה", "עינא", "בישא"]) ∧
    (eyeRules true c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (x : Bool) :
    (inPassage «joseph» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 67).take 11 = ["מה", "דגים", "שבים", "מים", "מכסים", "עליהם", "ואין", "עין", "רעה", "שולטת", "בהם"]) ∧
    (eyeRules false true = false ∧ eyeRules false false = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.JosephsSeedAndTheEvilEye
