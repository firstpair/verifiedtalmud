import VerifiedTalmud.Catalog
/-! 51a:5–9. One log. Not derived. -/
namespace Talmud.OilLogAnalogy
open Catalog

def paragraph5 : List String := ["או", "כלך", "לדרך", "זו", "נאמר", "כאן", "שמן", "ונאמר", "במנחת", "נדבה", "שמן", "מה", "להלן", "לוג", "אחד", "אף", "כאן", "לוג", "אחד"]
def paragraph6 : List String := ["נראה", "למי", "דומה", "דנין", "תבש\"ט", "מתבש\"ט", "תדיר", "(באה", "חובה)", "דוחה", "שבת", "דוחה", "טומאה"]
def paragraph7 : List String := ["ואין", "דנין", "תבש\"ט", "משאינו", "תבש\"ט"]
def paragraph8 : List String := ["או", "כלך", "לדרך", "זו", "דנין", "יגי\"ל", "מיגי\"ל", "יחיד", "בגלל", "עצמה", "(יין)", "לבונה"]
def paragraph9 : List String := ["ואין", "דנין", "יגי\"ל", "משאינו", "יגי\"ל"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev log4991 : Nat := 1

theorem textualCase  :
    ((words.drop 11).take 8 = ["מה", "להלן", "לוג", "אחד", "אף", "כאן", "לוג", "אחד"]) ∧
    (log4991 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 49).take 5 = ["ואין", "דנין", "יגי\"ל", "משאינו", "יגי\"ל"]) ∧
    (log4991 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OilLogAnalogy
