import VerifiedTalmud.Catalog
/-! 71b:11–13. The last clause of the Mishnah is first assigned to his view. Abaye reads the whole Mishnah as Rabbi Meir and makes it depend on whether the husband said “give.” -/
namespace Talmud.TellTheScribeYourself
open Catalog

def paragraph11 : List String := ["אימא", "סיפא", "עד", "שיאמר", "לסופר", "כתוב", "ולעדים", "חתומו", "אתאן", "לר'", "יוסי", "דאמר", "מילי", "לא", "מימסרן", "לשליח"]
def paragraph12 : List String := ["רישא", "ר\"מ", "וסיפא", "רבי", "יוסי", "אין", "רישא", "ר\"מ", "וסיפא", "רבי", "יוסי"]
def paragraph13 : List String := ["אביי", "אמר", "כולה", "רבי", "מאיר", "היא", "והכא", "במאי", "עסקינן", "דלא", "אמר", "תנו", "אי", "הכי", "עד", "שיאמר", "תנו", "מיבעי", "ליה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev delegable (yoseView : Bool) := !yoseView
abbrev getValid (toldScribeHimself saidGive : Bool) := toldScribeHimself || saidGive

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 10).take 3 = ["יוסי", "דאמר", "מילי"]) else
  if p = «abaye» then decide ((words.drop 27).take 1 = ["אביי"]) else
  if p = «rabbi-meir» then decide ((words.drop 30).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 12).take 4 = ["מילי", "לא", "מימסרן", "לשליח"]) ∧
    (delegable true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 29).take 10 = ["כולה", "רבי", "מאיר", "היא", "והכא", "במאי", "עסקינן", "דלא", "אמר", "תנו"]) ∧
    (getValid false g = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.TellTheScribeYourself
