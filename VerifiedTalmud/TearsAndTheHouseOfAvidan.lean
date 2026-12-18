import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 152a:1–3. The first flag marks tears from pain (as in the bathroom), the second tears from a drug, from laughter or from sharp produce. Tears of pain are bad; the others are good. The first flag marks old age, the second remaining strength. He answered the emperor in images of old age: the mountain is snow, its surroundings ice; the old and weak no longer come. -/
namespace Talmud.TearsAndTheHouseOfAvidan
open Catalog

def paragraph1 : List String := ["ושל", "בית", "הכסא", "רעות", "של", "סם", "ושל", "שחוק", "ושל", "פירות", "יפות"]
def paragraph2 : List String := ["(קהלת", "יב,", "ג)", "ביום", "שיזועו", "שומרי", "הבית", "והתעותו", "וגו'", "ביום", "שיזועו", "שומרי", "הבית", "אלו", "הכסלים", "והצלעות", "והתעותו", "אנשי", "החיל", "אלו", "שוקים", "ובטלו", "הטוחנות", "אלו", "שינים", "וחשכו", "הרואות", "בארובות", "אלו", "עינים"]
def paragraph3 : List String := ["א\"ל", "קיסר", "לר'", "יהושע", "בן", "חנניה", "מ\"ט", "לא", "אתית", "לבי", "אבידן", "א\"ל", "טור", "תלג", "סחרוני", "גלידין", "כלבוהי", "לא", "נבחין", "טחנוהי", "לא", "טוחנין", "בי", "רב", "אמרי", "אדלא", "אבידנא", "בחישנא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev tearsGood (fromPain goodCause : Bool) := !fromPain && goodCause
abbrev attendsDebate (aged strong : Bool) := !aged || strong

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 43).take 4 = ["לר'", "יהושע", "בן", "חנניה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «caesar1» then decide ((paragraph3.drop 1).take 1 = ["קיסר"]) else
  false

theorem textualCase (g : Bool) :
    (participant «caesar1» = true) ∧
    ((inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 4).take 7 = ["של", "סם", "ושל", "שחוק", "ושל", "פירות", "יפות"]) ∧
    (tearsGood true g = false ∧ tearsGood false true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (s : Bool) :
    (participant «caesar1» = true) ∧
    ((inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 53).take 4 = ["טור", "תלג", "סחרוני", "גלידין"]) ∧
    (attendsDebate true false = false ∧ attendsDebate false s = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TearsAndTheHouseOfAvidan
