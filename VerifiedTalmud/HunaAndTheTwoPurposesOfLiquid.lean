import VerifiedTalmud.Catalog
/-! 145a:4–5. Represent classification of a liquid destined for disposal separately from one used for polishing. Holding the first fixed, changing the second leaves the olive test unchanged but reverses the answer in the other dispute. With the two classifications independent as in the proposed distinction, no function of the first verdict predicts the second on every assignment. This shows why the parallel dispute by itself is inconclusive. -/
namespace Talmud.HunaAndTheTwoPurposesOfLiquid
open Catalog

def paragraph4 : List String := ["לידע", "אם", "הגיעו", "זיתיו", "למסוק", "אם", "לאו", "לא", "הוכשר", "רבי", "יהודה", "אומר", "הוכשר", "מאי", "לאו", "בהא", "קמיפלגי", "דמ\"ס", "משקה", "העומד", "לאיבוד", "משקה", "הוא", "ומ\"ס", "לאו", "משקה", "הוא"]
def paragraph5 : List String := ["אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "הני", "תנאי", "במשקה", "העומד", "לאיבוד", "פליגי", "והנך", "תנאי", "במשקה", "העומד", "לצחצחו", "קמיפלגי"]

def words : List String := paragraph4 ++ paragraph5
def liquid (lost polish : Bool) (test : Bool) := if test then lost else polish

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 2 = ["רבי", "יהודה"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 28).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 0).take 5 = ["לידע", "אם", "הגיעו", "זיתיו", "למסוק"] ∧
     (words.drop 35).take 4 = ["במשקה", "העומד", "לאיבוד", "פליגי"] ∧
     (words.drop 41).take 4 = ["במשקה", "העומד", "לצחצחו", "קמיפלגי"]) ∧
    (liquid a b true = liquid a (!b) true ∧ liquid a b false ≠ liquid a (!b) false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 33).take 6 = ["הני", "תנאי", "במשקה", "העומד", "לאיבוד", "פליגי"] ∧
     (words.drop 39).take 6 = ["והנך", "תנאי", "במשקה", "העומד", "לצחצחו", "קמיפלגי"]) ∧
    (¬ ∃ f : Bool → Bool, ∀ a b, f (liquid a b true) = liquid a b false) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have e := (h false true).symm.trans (h false false); contradiction

end Talmud.HunaAndTheTwoPurposesOfLiquid
