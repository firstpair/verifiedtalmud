import VerifiedTalmud.Catalog
/-! 104b:12–13. The first flag marks fowl, which Agra’s teaching lets one eat freely with cheese. Rav Yitzḥak son of Rav Mesharshiya and Agra have no catalog entry. By day he can see that his hands are clean. -/
namespace Talmud.CheeseThenMeatByDay
open Catalog

def paragraph12 : List String := ["רב", "יצחק", "בריה", "דרב", "משרשיא", "איקלע", "לבי", "רב", "אשי", "אייתו", "ליה", "גבינה", "אכל", "אייתו", "ליה", "בשרא", "אכל", "ולא", "משא", "ידיה", "אמרי", "ליה", "והא", "תאני", "אגרא", "חמוה", "דרבי", "אבא", "עוף", "וגבינה", "נאכלין", "באפיקורן", "עוף", "וגבינה", "אין", "בשר", "וגבינה", "לא"]
def paragraph13 : List String := ["אמר", "להו", "הני", "מילי", "בליליא", "אבל", "ביממא", "הא", "חזינא"]

def words : List String := paragraph12 ++ paragraph13
abbrev mustWash (fowl night : Bool) := !fowl && night

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 6).take 3 = ["לבי", "רב", "אשי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 32).take 6 = ["עוף", "וגבינה", "אין", "בשר", "וגבינה", "לא"]) ∧
    (mustWash f true = false ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (n : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 40).take 7 = ["הני", "מילי", "בליליא", "אבל", "ביממא", "הא", "חזינא"]) ∧
    (mustWash false n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.CheeseThenMeatByDay
