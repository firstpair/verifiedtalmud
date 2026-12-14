import VerifiedTalmud.Catalog
/-! 23b:6–7. On his view one is flogged for eating it, so it is plainly leaven. The first flag takes Rabbi Meir’s view, the second says one is flogged for it. Is siur a doubt, so that bringing it fulfills the vow whichever it is, or a third kind that is neither, so that he does not fulfill it? The first flag says it is a doubt, the second that it is a kind of its own. -/
namespace Talmud.SiurMeirYehudaThanksgiving
open Catalog

def paragraph6 : List String := ["ואי", "דר\"מ", "לר'", "מאיר", "מדלקי", "עליה", "חמץ", "הוא"]
def paragraph7 : List String := ["אלא", "דרבי", "יהודה", "לרבי", "יהודה", "מאי", "ספיקא", "הויא", "ונפיק", "ממה", "נפשך", "או", "דלמא", "בריה", "הוא", "ולא", "נפיק"]

def words : List String := paragraph6 ++ paragraph7
abbrev certainChametz (meirView flogged : Bool) : Bool := meirView && flogged
abbrev fulfills (isDoubt isThirdKind : Bool) : Bool := isDoubt && !isThirdKind

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 3 = ["לר'", "מאיר", "מדלקי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 3 = ["אלא", "דרבי", "יהודה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 6 = ["לר'", "מאיר", "מדלקי", "עליה", "חמץ", "הוא"]) ∧
    (certainChametz true true = true ∧ certainChametz false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 5 = ["ספיקא", "הויא", "ונפיק", "ממה", "נפשך"]) ∧
    (fulfills true false = true ∧ fulfills d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SiurMeirYehudaThanksgiving
