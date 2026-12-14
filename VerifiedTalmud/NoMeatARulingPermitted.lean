import VerifiedTalmud.Catalog
/-! 44b:4–5. The flags mark an animal a Sage ruled upon and the stringency of “no piggul flesh came into my mouth”. Ezekiel boasts that he never ate such meat; the word “Alas” opens his statement. The flags mark eating an animal and its priestly gifts having been separated. One reading: never meat a Sage had ruled upon; in Rabbi Natan’s name: never meat whose gifts had not been separated. -/
namespace Talmud.NoMeatARulingPermitted
open Catalog

def paragraph4 : List String := ["וכיון", "דאורי", "בה", "חכם", "היכי", "אכל", "מינה", "והא", "כתיב", "(יחזקאל", "ד,", "יד)", "ואומר", "אהה", "ה'", "אלהים", "הנה", "נפשי", "לא", "מטומאה", "ונבלה", "וטרפה", "לא", "אכלתי", "מנעורי", "ועד", "עתה", "ולא", "בא", "בפי", "בשר", "פגול"]
def paragraph5 : List String := ["הנה", "נפשי", "לא", "מטומאה", "שלא", "הרהרתי", "ביום", "לבא", "לידי", "טומאה", "בלילה", "ונבלה", "וטרפה", "לא", "אכלתי", "שלא", "אכלתי", "בשר", "כוס", "כוס", "מעולם", "ולא", "בא", "בפי", "בשר", "פגול", "שלא", "אכלתי", "מבהמה", "שהורה", "בה", "חכם", "משום", "ר'", "נתן", "אמרו", "שלא", "אכלתי", "מבהמה", "שלא", "הורמו", "מתנותיה"]

def words : List String := paragraph4 ++ paragraph5
abbrev mayEat (sageRuled strict : Bool) := !(sageRuled && strict)
abbrev giftsTaken (eatsIt giftsSeparated : Bool) := !eatsIt || giftsSeparated

def inPassage (p : Person) : Bool :=
  if p = «ezekiel» then decide ((words.drop 13).take 1 = ["אהה"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 65).take 2 = ["ר'", "נתן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «ezekiel» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 0).take 7 = ["וכיון", "דאורי", "בה", "חכם", "היכי", "אכל", "מינה"]) ∧
    (mayEat true true = false ∧ mayEat false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (e : Bool) :
    (inPassage «ezekiel» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 58).take 6 = ["שלא", "אכלתי", "מבהמה", "שהורה", "בה", "חכם"]) ∧
    (giftsTaken true false = false ∧ giftsTaken e true = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.NoMeatARulingPermitted
