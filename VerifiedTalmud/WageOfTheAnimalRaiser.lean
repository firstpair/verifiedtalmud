import VerifiedTalmud.Catalog
/-! 68b:5–6. If he ate with the owner, even a single dried fig, that is his wage, however much or little; Rabbi Meir and Rabbi Shimon ben Yoḥai differ. Only an animal that works for its food may be; the first flag marks working. -/
namespace Talmud.WageOfTheAnimalRaiser
open Catalog

def paragraph5 : List String := ["תנו", "רבנן", "כמה", "הוא", "שכרו", "בין", "מרובה", "ובין", "מועט", "דברי", "ר'", "מאיר", "רבי", "יהודה", "אומר", "אפילו", "לא", "טבל", "עמו", "אלא", "בציר", "ולא", "אכל", "עמו", "אלא", "גרוגרת", "אחת", "זהו", "שכרו", "ר'", "שמעון", "בן", "יוחאי", "אומר", "נותן", "לו", "שכרו", "משלם"]
def paragraph6 : List String := ["תנו", "רבנן", "אין", "שמין", "לא", "את", "העזים", "ולא", "את", "הרחלים", "ולא", "כל", "דבר", "שאינו", "עושה", "ואוכל", "למחצה"]

def words : List String := paragraph5 ++ paragraph6
abbrev wagePaidYehuda (ateWithHim muchOrLittle : Bool) := ateWithHim
abbrev appraisable (works eats : Bool) := works && eats

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 9).take 3 = ["דברי", "ר'", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 12).take 3 = ["רבי", "יהודה", "אומר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 30).take 4 = ["שמעון", "בן", "יוחאי", "אומר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 21).take 8 = ["ולא", "אכל", "עמו", "אלא", "גרוגרת", "אחת", "זהו", "שכרו"]) ∧
    (wagePaidYehuda true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 48).take 7 = ["ולא", "כל", "דבר", "שאינו", "עושה", "ואוכל", "למחצה"]) ∧
    (appraisable false e = false ∧ appraisable true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.WageOfTheAnimalRaiser
