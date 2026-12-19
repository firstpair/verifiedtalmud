import VerifiedTalmud.Catalog
/-! 40b:1–2. Learn from each other. Not alike. -/
namespace Talmud.LearnFromEachOther
open Catalog

def paragraph1 : List String := ["ואימא", "חדא", "חדא", "כדכתיבא", "דא\"כ", "ליכתבינהו", "רחמנא", "בחדא", "כיון", "דכולהו", "בהדי", "הדדי", "כתיבא", "מהדדי", "ילפי", "וכיון", "דילפי", "מהדדי", "כמאן", "דכתיב", "בחדא", "דמי"]
def paragraph2 : List String := ["והא", "לא", "דמיא", "להדדי", "(סימן", "פל\"ט", "סיי\"ף", "התרא\"ה)"]

def words : List String := paragraph1 ++ paragraph2
abbrev together3976 : Bool := true

theorem textualCase  :
    ((words.drop 8).take 7 = ["כיון", "דכולהו", "בהדי", "הדדי", "כתיבא", "מהדדי", "ילפי"]) ∧
    (together3976 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 4 = ["והא", "לא", "דמיא", "להדדי"]) ∧
    (together3976 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LearnFromEachOther
