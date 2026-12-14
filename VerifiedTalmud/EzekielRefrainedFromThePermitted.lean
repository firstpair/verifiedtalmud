import VerifiedTalmud.Catalog
/-! 37b:5–7. The flags mark that the priestly gifts were separated from the animal and that Rabbi Natan’s reading is followed. On that reading he avoided only animals whose gifts had not been separated. The flags mark that such an animal is permitted and that Ezekiel refrained from it. Refraining shows greatness only if the animal was permitted. -/
namespace Talmud.EzekielRefrainedFromThePermitted
open Catalog

def paragraph5 : List String := ["ואיבעית", "אימא", "מהכא", "(יחזקאל", "ד,", "יד)", "ואומר", "אהה", "ה'", "אלהים", "הנה", "נפשי", "לא", "מטומאה", "ונבלה", "וטרפה", "לא", "אכלתי", "מנעורי", "ועד", "עתה", "ולא", "בא", "בפי", "בשר", "פגול"]
def paragraph6 : List String := ["הנה", "נפשי", "לא", "מטומאה", "שלא", "הרהרתי", "ביום", "לבא", "לידי", "טומאה", "בלילה", "ונבלה", "וטרפה", "לא", "אכלתי", "מנעורי", "שלא", "אכלתי", "בשר", "כוס", "כוס", "מעולם", "ולא", "בא", "בפי", "בשר", "פגול", "שלא", "אכלתי", "מבהמה", "שהורה", "בה", "חכם", "משום", "רבי", "נתן", "אמרו", "שלא", "אכלתי", "מבהמה", "שלא", "הורמו", "מתנותיה"]
def paragraph7 : List String := ["אי", "אמרת", "בשלמא", "שריא", "היינו", "רבותיה", "דיחזקאל", "אלא", "אי", "אמרת", "אסירא", "מאי", "רבותיה", "דיחזקאל"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev refrained (giftsRemoved natanReading : Bool) : Bool := natanReading && !giftsRemoved
abbrev greatness (permitted abstained : Bool) : Bool := permitted && abstained

def inPassage (p : Person) : Bool :=
  if p = «ezekiel» then decide ((words.drop 73).take 3 = ["היינו", "רבותיה", "דיחזקאל"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 59).take 4 = ["משום", "רבי", "נתן", "אמרו"]) else
  false

theorem textualCase (g n : Bool) :
    (inPassage «ezekiel» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 63).take 6 = ["שלא", "אכלתי", "מבהמה", "שלא", "הורמו", "מתנותיה"]) ∧
    (refrained false true = true ∧ (refrained g n = true → n = true ∧ g = false)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases n <;> decide

theorem consequence (a : Bool) :
    (inPassage «ezekiel» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 69).take 6 = ["אי", "אמרת", "בשלמא", "שריא", "היינו", "רבותיה"]) ∧
    (greatness false a = false ∧ greatness true true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.EzekielRefrainedFromThePermitted
