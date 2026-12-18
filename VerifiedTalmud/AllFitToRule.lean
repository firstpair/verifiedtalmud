import VerifiedTalmud.Catalog
/-! 4b:11–12. The flag says whether a judge was unfit. All must be fit. -/
namespace Talmud.AllFitToRule
open Catalog

def paragraph11 : List String := ["מתני׳", "הורו", "ב\"ד", "וידע", "אחד", "מהן", "שטעו", "ואמר", "להן", "טועין", "אתם", "או", "שלא", "היה", "מופלא", "של", "ב\"ד", "שם", "או", "שהיה", "אחד", "מהן", "גר", "או", "ממזר", "או", "נתין", "או", "זקן", "שלא", "ראוי", "לבנים", "ה\"ז", "פטור"]
def paragraph12 : List String := ["שנאמ'", "כאן", "עדה", "ונאמר", "להלן", "עדה", "מה", "עדה", "האמורה", "להלן", "כולן", "ראוין", "להוראה", "אף", "עדה", "האמורה", "כאן", "עד", "שיהיו", "כולן", "ראוין", "להוראה:"]

def words : List String := paragraph11 ++ paragraph12
abbrev exempt3224 (unfitJudge : Bool) : Bool := unfitJudge

theorem textualCase  :
    ((words.drop 18).take 7 = ["או", "שהיה", "אחד", "מהן", "גר", "או", "ממזר"]) ∧
    (exempt3224 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 47).take 9 = ["אף", "עדה", "האמורה", "כאן", "עד", "שיהיו", "כולן", "ראוין", "להוראה:"]) ∧
    (exempt3224 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AllFitToRule
