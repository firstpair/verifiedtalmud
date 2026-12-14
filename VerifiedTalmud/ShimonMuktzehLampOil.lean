import VerifiedTalmud.Catalog
/-! 45a:3–5. A true flag marks oil in a lamp while it burns. A true flag marks an advance stipulation. -/
namespace Talmud.ShimonMuktzehLampOil
open Catalog

def paragraph3 : List String := ["בעא", "מיניה", "ריש", "לקיש", "מר'", "יוחנן", "חטים", "שזרען", "בקרקע", "וביצים", "שתחת", "תרנגולת", "מהו", "כי", "לית", "ליה", "לר'", "שמעון", "מוקצה", "היכא", "דלא", "דחייה", "בידים", "היכא", "דדחייה", "בידים", "אית", "ליה", "מוקצה", "או", "דילמא", "לא", "שנא", "א\"ל", "אין", "מוקצה", "לרבי", "שמעון", "אלא", "שמן", "שבנר", "בשעה", "שהוא", "דולק", "הואיל", "והוקצה", "למצותו", "הוקצה", "לאיסורו"]
def paragraph4 : List String := ["ולית", "ליה", "הוקצה", "למצותו", "והתניא", "סיככה", "כהלכתה", "ועיטרה", "בקרמים", "ובסדינין", "המצויירין", "ותלה", "בה", "אגוזין", "אפרסקין", "שקדים", "ורמונין", "ואפרכלי", "של", "ענבים", "ועטרות", "של", "שבולין", "יינות", "שמנים", "וסלתות", "אסור", "להסתפק", "מהן", "עד", "מוצאי", "י\"ט", "האחרון", "ואם", "התנה", "עליהן", "הכל", "לפי", "תנאו"]
def paragraph5 : List String := ["וממאי", "דר'", "שמעון", "היא", "דתני", "ר'", "חייא", "בר", "יוסף", "קמיה", "דר'", "יוחנן", "אין", "נוטלין", "עצים", "מן", "הסוכה", "בי\"ט", "אלא", "מן", "הסמוך", "לה", "ור'", "שמעון", "מתיר", "ושוין", "בסוכת", "החג", "בחג", "שהיא", "אסורה", "ואם", "התנה", "עליה", "הכל", "לפי", "תנאו", "כעין", "שמן", "שבנר", "קאמרינן", "הואיל", "והוקצה", "למצותו", "הוקצה", "לאיסורו", "איתמר", "נמי", "א\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "אין", "מוקצה", "לרבי", "שמעון", "אלא", "כעין", "שמן", "שבנר", "בשעה", "שהוא", "דולק", "הואיל", "והוקצה", "למצותו", "הוקצה", "לאיסורו"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev setAside (lampOilBurning : Bool) := lampOilBurning
abbrev mayUse (stipulated : Bool) := stipulated

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 2).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 1 = ["יוחנן"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 36).take 2 = ["לרבי", "שמעון"]) else
  if p = «rav-hiyya-b-yosef» then decide ((words.drop 94).take 3 = ["חייא", "בר", "יוסף"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-hiyya-b-yosef» = true ∧
     (words.drop 34).take 10 = ["אין", "מוקצה", "לרבי", "שמעון", "אלא", "שמן", "שבנר", "בשעה", "שהוא", "דולק"]) ∧
    (setAside o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-hiyya-b-yosef» = true ∧
     (words.drop 82).take 6 = ["ואם", "התנה", "עליהן", "הכל", "לפי", "תנאו"] ∧
     (words.drop 113).take 6 = ["ושוין", "בסוכת", "החג", "בחג", "שהיא", "אסורה"]) ∧
    (mayUse s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ShimonMuktzehLampOil
