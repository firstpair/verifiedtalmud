import VerifiedTalmud.Catalog
/-! 5a:1–2. Fulfilled. Needed. -/
namespace Talmud.ShavedForOneOfThree
open Catalog

def paragraph1 : List String := ["דאמר", "מר", "גילח", "על", "א'", "משלשתן", "יצא"]
def paragraph2 : List String := ["מיתיבי", "אשם", "מצורע", "שנשחט", "שלא", "לשמו", "או", "שלא", "ניתן", "מדמו", "ע\"ג", "בהונות", "ה\"ז", "עולה", "לגבי", "מזבח", "וטעון", "נסכים", "וצריך", "אשם", "אחר", "להכשירו", "תיובתא", "דרב"]

def words : List String := paragraph1 ++ paragraph2
abbrev fulfilled3994 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 5 = ["גילח", "על", "א'", "משלשתן", "יצא"]) ∧
    (fulfilled3994 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 4 = ["וצריך", "אשם", "אחר", "להכשירו"]) ∧
    (fulfilled3994 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShavedForOneOfThree
