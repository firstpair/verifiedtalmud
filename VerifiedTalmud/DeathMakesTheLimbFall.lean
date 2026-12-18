import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 73b:5–8. The flags record that the animal died without slaughter and that it was slaughtered. The flags record slaughter and the dissenting view of the mishna, which denies it. -/
namespace Talmud.DeathMakesTheLimbFall
open Catalog

def paragraph5 : List String := ["אמר", "רב", "יצחק", "בר", "יוסף", "א\"ר", "יוחנן", "הכל", "מודים", "שמיתה", "עושה", "ניפול", "ואין", "שחיטה", "עושה", "ניפול"]
def paragraph6 : List String := ["במאי", "עסקינן", "אילימא", "באבר", "דעובר", "מיפלג", "פליגי", "אלא", "באבר", "דבהמה", "מיתה", "תנינא", "שחיטה", "תנינא"]
def paragraph7 : List String := ["מיתה", "תנינא", "מתה", "הבהמה", "הבשר", "צריך", "הכשר", "והאבר", "מטמא", "משום", "אבר", "מן", "החי", "ואינו", "מטמא", "משום", "אבר", "מן", "הנבלה", "דברי", "ר'", "מאיר"]
def paragraph8 : List String := ["שחיטה", "נמי", "תנינא", "נשחטה", "בהמה", "הוכשרו", "בדמיה", "דברי", "ר\"מ", "ר\"ש", "אומר", "לא", "הוכשרו"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev limbFallen (died slaughtered : Bool) := died && !slaughtered
abbrev susceptible (slaughtered dissent : Bool) := slaughtered && !dissent

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-yosef» then decide ((words.drop 0).take 5 = ["אמר", "רב", "יצחק", "בר", "יוסף"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 3 = ["א\"ר", "יוחנן", "הכל"]) else
  if p = «rabbi-meir» then decide ((words.drop 49).take 3 = ["דברי", "ר'", "מאיר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((paragraph8.drop 9).take 2 = ["ר\"ש", "אומר"]) else
  false

theorem textualCase (d : Bool) :
    (participant «shimon-bar-yochai» = true) ∧
    ((inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 7).take 9 = ["הכל", "מודים", "שמיתה", "עושה", "ניפול", "ואין", "שחיטה", "עושה", "ניפול"]) ∧
    (limbFallen d true = false ∧ limbFallen true false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s r : Bool) :
    (participant «shimon-bar-yochai» = true) ∧
    ((inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 55).take 4 = ["נשחטה", "בהמה", "הוכשרו", "בדמיה"]) ∧
    (susceptible s r = true ↔ s = true ∧ r = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

end Talmud.DeathMakesTheLimbFall
