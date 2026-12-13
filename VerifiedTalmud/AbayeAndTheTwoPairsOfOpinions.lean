import VerifiedTalmud.Catalog
/-! 51b:4–5. Encode Rav and Meir as the first members of their respective pairs. Reversing one member changes the match, and reversing both preserves it. The matching table makes the earlier authority a unique identifier within the proposed pair. This checks the arrangement independently of deciding which rule prevails. -/
namespace Talmud.AbayeAndTheTwoPairsOfOpinions
open Catalog

def paragraph4 : List String := ["מיתיבי", "הנושא", "והנותן", "באמנה", "והאומר", "לחבירו", "ע\"מ", "שאין", "לך", "עלי", "אונאה", "אין", "לו", "עליו", "אונאה", "לרב", "דאמר", "אנא", "דאמרי", "אפילו", "לר'", "יהודה", "הא", "מני"]
def paragraph5 : List String := ["אמר", "אביי", "מחוורתא", "רב", "אמר", "כר\"מ", "ושמואל", "דאמר", "כר'", "יהודה"]

def words : List String := paragraph4 ++ paragraph5
def aligned (rav meir : Bool) := rav == meir

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 25).take 1 = ["אביי"]) else
  if p = «rav» then decide ((words.drop 27).take 2 = ["רב", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 30).take 1 = ["ושמואל"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 21).take 1 = ["יהודה"]) else
  false

theorem textualCase (r m : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 27).take 3 = ["רב", "אמר", "כר\"מ"] ∧
     (words.drop 30).take 4 = ["ושמואל", "דאמר", "כר'", "יהודה"]) ∧
    (aligned (!r) m ≠ aligned r m ∧ aligned (!r) (!m) = aligned r m) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases m <;> decide

theorem consequence (x y m : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 15).take 4 = ["לרב", "דאמר", "אנא", "דאמרי"] ∧
     (words.drop 24).take 3 = ["אמר", "אביי", "מחוורתא"]) ∧
    ((aligned x m = true ∧ aligned y m = true) → x = y) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> cases m <;> decide

end Talmud.AbayeAndTheTwoPairsOfOpinions
