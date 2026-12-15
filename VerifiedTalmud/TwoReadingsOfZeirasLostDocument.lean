import VerifiedTalmud.Catalog
/-! 27b:2–3. Assume frequent caravans. On the first reading of Zeira an established namesake is required to withhold the document. The second report withholds even without an established namesake. The next paragraph explicitly identifies Zeira and Rabbah. -/
namespace Talmud.TwoReadingsOfZeirasLostDocument
open Catalog

def paragraph2 : List String := ["איכא", "דאמרי", "והוא", "שהוחזקו", "הוא", "דלא", "ליהדר", "והיינו", "דרבה", "ואיכא", "דאמרי", "אע\"ג", "דלא", "הוחזקו", "לא", "ליהדר", "ופליגא", "דרבה"]
def paragraph3 : List String := ["בשלמא", "דרבה", "לא", "אמר", "כר'", "זירא", "מתני'", "אלימא", "ליה", "לאקשויי", "אלא", "רבי", "זירא", "מאי", "טעמא", "לא", "אמר", "כרבה"]

def words : List String := paragraph2 ++ paragraph3
abbrev withhold (strict sameNames : Bool) := strict || sameNames

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 8).take 1 = ["דרבה"]) else
  if p = «rav-zera» then decide ((words.drop 29).take 2 = ["רבי", "זירא"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 2).take 7 = ["והוא", "שהוחזקו", "הוא", "דלא", "ליהדר", "והיינו", "דרבה"]) ∧
    (withhold false n = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 12).take 6 = ["דלא", "הוחזקו", "לא", "ליהדר", "ופליגא", "דרבה"]) ∧
    ((withhold true n ≠ withhold false n) ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.TwoReadingsOfZeirasLostDocument
