import VerifiedTalmud.Catalog
/-! 29b:11–12. In the homily the open exit requires no help, while the return through the suspended leg is assisted. Associate purification with return and the contrary choice with exit. Each path is open under its stated response, but only return requires aid. -/
namespace Talmud.TheHangingLegAndTheWayBack
open Catalog

def paragraph11 : List String := ["ומפני", "מה", "נברא", "העולם", "הזה", "בה\"י", "מפני", "שדומה", "לאכסדרה", "שכל", "הרוצה", "לצאת", "יצא", "ומ\"ט", "תליא", "כרעיה", "דאי", "הדר", "בתשובה", "מעיילי", "ליה"]
def paragraph12 : List String := ["וליעייל", "בהך", "לא", "מסתייעא", "מילתא", "כדריש", "לקיש", "דאמר", "ריש", "לקיש", "מאי", "דכתיב", "(משלי", "ג,", "לד)", "אם", "ללצים", "הוא", "יליץ", "ולענוים", "יתן", "חן", "בא", "לטהר", "מסייעין", "אותו", "בא", "לטמא", "פותחין", "לו", "ומ\"ט", "אית", "ליה", "תאגא", "אמר", "הקב\"ה", "אם", "חוזר", "[בו]", "אני", "קושר", "לו", "קשר"]

def words : List String := paragraph11 ++ paragraph12
inductive Way where | exitPath | returnPath deriving DecidableEq
open Way
abbrev assisted (w : Way) := w = returnPath
abbrev accessible (w : Way) (help : Bool) := w = exitPath ∨ help = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 29).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 9).take 4 = ["שכל", "הרוצה", "לצאת", "יצא"] ∧
     (words.drop 16).take 5 = ["דאי", "הדר", "בתשובה", "מעיילי", "ליה"] ∧
     (words.drop 21).take 5 = ["וליעייל", "בהך", "לא", "מסתייעא", "מילתא"]) ∧
    (accessible exitPath false ∧ ¬ accessible returnPath false ∧ accessible returnPath true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Way) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 28).take 3 = ["דאמר", "ריש", "לקיש"] ∧
     (words.drop 43).take 8 = ["בא", "לטהר", "מסייעין", "אותו", "בא", "לטמא", "פותחין", "לו"]) ∧
    (accessible w (decide (assisted w)) ∧ (assisted w ↔ ¬ accessible w false)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TheHangingLegAndTheWayBack
