import VerifiedTalmud.Catalog
/-! 86a:12. The flags record fanning by his daughter and a wind that rose. The story contrasts the fan he offered to pay for with the wind that came unasked. -/
namespace Talmud.FanOrWind
open Catalog

def words : List String := ["רבי", "שמעון", "בן", "חלפתא", "בעל", "בשר", "הוה", "יומא", "חד", "הוה", "חמימא", "ליה", "הוה", "סליק", "ויתיב", "אשינא", "דטורא", "אמר", "לה", "לברתיה", "בתי", "הניפי", "עלי", "במניפא", "ואני", "אתן", "ליך", "ככרין", "דנרד", "אדהכי", "נשבא", "זיקא", "אמר", "כמה", "ככרין", "דנרד", "למרי", "דיכי"]

abbrev cooled (fan wind : Bool) := fan || wind

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-chalafta» then decide ((words.drop 1).take 3 = ["שמעון", "בן", "חלפתא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «shimon-b-chalafta» = true ∧
     (words.drop 29).take 3 = ["אדהכי", "נשבא", "זיקא"]) ∧
    (cooled false w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (f w : Bool) :
    (inPassage «shimon-b-chalafta» = true ∧
     (words.drop 20).take 4 = ["בתי", "הניפי", "עלי", "במניפא"]) ∧
    (cooled f w = false ↔ f = false ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases w <;> decide

end Talmud.FanOrWind
