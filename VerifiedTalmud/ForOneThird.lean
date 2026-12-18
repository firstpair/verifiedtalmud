import VerifiedTalmud.Catalog
/-! 13b:1–2. The flag says whether the produce reached a third. Another verse covers it. -/
namespace Talmud.ForOneThird
open Catalog

def paragraph1 : List String := ["אל", "תקרי", "לשלש", "אלא", "לשליש"]
def paragraph2 : List String := ["והא", "מיבעי", "ליה", "לגופיה", "כתיב", "קרא", "אחרינא", "(ויקרא", "כה,", "כב)", "וזרעתם", "את", "השנה", "השמינית", "ואכלתם", "מן", "התבואה", "ישן", "עד", "השנה", "התשיעית"]

def words : List String := paragraph1 ++ paragraph2
abbrev titheYear3364 (third : Bool) : Bool := third

theorem textualCase  :
    ((words.drop 0).take 5 = ["אל", "תקרי", "לשלש", "אלא", "לשליש"]) ∧
    (titheYear3364 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["והא", "מיבעי", "ליה", "לגופיה"]) ∧
    (titheYear3364 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ForOneThird
