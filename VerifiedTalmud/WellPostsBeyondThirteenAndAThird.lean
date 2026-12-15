import VerifiedTalmud.Catalog
/-! 19b:14–15. Measured in thirds of a cubit, thirteen and a third cubits are 40 thirds; a gap of 41 thirds exceeds the limit, which is the case Abaye asks about. Rabba is Rabba bar Naḥmani, Rabbi Yehuda the Tanna Rabbi Yehuda bar Ilai. Even a kor or two kor of area, provided the enclosure is valid; the first flag marks a valid enclosure. -/
namespace Talmud.WellPostsBeyondThirteenAndAThird
open Catalog

def paragraph14 : List String := ["בעא", "מיניה", "אביי", "מרבה", "יותר", "משלש", "עשרה", "אמה", "ושליש", "לר'", "יהודה", "מהו", "פשוטין", "עביד", "או", "בדיומדין", "מאריך"]
def paragraph15 : List String := ["א\"ל", "תניתוה", "כמה", "הן", "מקורבין", "כדי", "ראשה", "ורובה", "של", "פרה", "וכמה", "מרוחקין", "אפי'", "כור", "ואפי'", "כוריים"]

def words : List String := paragraph14 ++ paragraph15
abbrev gapOk (gapThirds limitThirds : Nat) : Bool := decide (gapThirds ≤ limitThirds)
abbrev farAllowed (kor : Nat) (enclosed : Bool) : Bool := decide (0 < kor) && enclosed

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 4 = ["בעא", "מיניה", "אביי", "מרבה"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 3).take 1 = ["מרבה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 2 = ["לר'", "יהודה"]) else
  false

theorem textualCase (g : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 5 = ["יותר", "משלש", "עשרה", "אמה", "ושליש"]) ∧
    (g = 41 → gapOk g 40 = false) := by
  refine ⟨by decide, ?_⟩
  intro e
  subst e
  decide

theorem consequence (e : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 27).take 2 = ["וכמה", "מרוחקין"]) ∧
    (farAllowed 2 e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.WellPostsBeyondThirteenAndAThird
