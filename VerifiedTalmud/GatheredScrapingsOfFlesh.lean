import VerifiedTalmud.Catalog
/-! 121a:5–7. The number counts olive-bulks in one place; the flag marks scrapings that were gathered, as Rav Huna adds. The first flag selects Rabbi Yoḥanan rather than Reish Lakish; the second marks flesh the knife scraped off rather than a tendon. -/
namespace Talmud.GatheredScrapingsOfFlesh
open Catalog

def paragraph5 : List String := ["ת\"ש", "ר'", "יהודה", "אומר", "האלל", "המכונס", "אם", "יש", "כזית", "במקום", "אחד", "חייבין", "עליו", "ואמר", "רב", "הונא", "והוא", "שכנסו"]
def paragraph6 : List String := ["בשלמא", "למ\"ד", "בשר", "שפלטתו", "סכין", "היינו", "דכי", "איכא", "כזית", "מיחייב", "אלא", "למ\"ד", "מרטקא", "כי", "איכא", "כזית", "מאי", "הוי", "עץ", "בעלמא", "הוא"]
def paragraph7 : List String := ["אליבא", "דר'", "יהודה", "לא", "פליגי", "כי", "פליגי", "אליבא", "דרבנן", "ר'", "יוחנן", "אמר", "מרטקא", "נמי", "מצטרף", "וריש", "לקיש", "אמר", "דוקא", "בשר", "שפלטתו", "סכין", "אבל", "מרטקא", "לא", "מצטרף"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev liableAlal (olives : Nat) (gathered : Bool) : Bool := decide (olives ≥ 1) && gathered
abbrev combines (yochanan knifeFlesh : Bool) : Bool := yochanan || knifeFlesh

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  if p = «rav-huna» then decide ((words.drop 15).take 1 = ["הונא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 49).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 55).take 1 = ["לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 6).take 7 = ["אם", "יש", "כזית", "במקום", "אחד", "חייבין", "עליו"]) ∧
    (liableAlal 1 true = true ∧ liableAlal 1 false = false ∧ liableAlal 0 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 50).take 4 = ["אמר", "מרטקא", "נמי", "מצטרף"]) ∧
    (combines false k = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.GatheredScrapingsOfFlesh
