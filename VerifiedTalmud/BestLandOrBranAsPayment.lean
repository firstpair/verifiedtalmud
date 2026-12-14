import VerifiedTalmud.Catalog
/-! 7a:10–13. The first flag marks payment made of the payer’s own accord, the second payment from his best land. “Of the best” seems to exclude anything else, yet a baraita accepts any article of value, even bran. Of his own accord he may pay with anything; when the court compels him he pays from the best. Ulla son of Rav Ilai reads “he shall pay” as payment under compulsion. -/
namespace Talmud.BestLandOrBranAsPayment
open Catalog

def paragraph10 : List String := ["רמי", "ליה", "אביי", "לרבא", "כתיב", "מיטב", "שדהו", "ומיטב", "כרמו", "ישלם", "מיטב", "אין", "מידי", "אחרינא", "לא"]
def paragraph11 : List String := ["והתניא", "(שמות", "כא,", "לד)", "ישיב", "לרבות", "שוה", "כסף", "ואפילו", "סובין"]
def paragraph12 : List String := ["לא", "קשיא", "כאן", "מדעתו", "כאן", "בעל", "כרחו"]
def paragraph13 : List String := ["אמר", "עולא", "בריה", "דרב", "עילאי", "דיקא", "נמי", "דכתיב", "ישלם", "בעל", "כרחו"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev acceptable (voluntary best : Bool) : Bool := voluntary || best

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["רמי", "ליה", "אביי"]) else
  if p = «rava» then decide ((words.drop 3).take 1 = ["לרבא"]) else
  if p = «rav-ulla-b-rav-ilai» then decide ((words.drop 33).take 4 = ["עולא", "בריה", "דרב", "עילאי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ulla-b-rav-ilai» = true ∧
     (words.drop 10).take 5 = ["מיטב", "אין", "מידי", "אחרינא", "לא"]) ∧
    (acceptable false b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ulla-b-rav-ilai» = true ∧
     (words.drop 37).take 6 = ["דיקא", "נמי", "דכתיב", "ישלם", "בעל", "כרחו"]) ∧
    (acceptable true b = true ∧ acceptable false false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BestLandOrBranAsPayment
