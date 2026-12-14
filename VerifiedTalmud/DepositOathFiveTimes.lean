import VerifiedTalmud.Catalog
/-! 36b:9–10. The flags record an oath in his own words and an answer of amen to another’s adjuration. Each denial counts separately because, as Rabbi Shimon explains, he could have confessed after each. -/
namespace Talmud.DepositOathFiveTimes
open Catalog

def paragraph9 : List String := ["שבועת", "הפקדון", "כיצד", "אמר", "לו", "תן", "לי", "פקדוני", "שיש", "לי", "בידך", "שבועה", "שאין", "לך", "בידי", "או", "שאמר", "לו", "אין", "לך", "בידי", "משביעך", "אני", "ואמר", "אמן", "הרי", "זה", "חייב"]
def paragraph10 : List String := ["השביע", "עליו", "חמש", "פעמים", "בין", "בפני", "בית", "דין", "ובין", "שלא", "בפני", "ב\"ד", "וכפר", "חייב", "על", "כל", "אחת", "ואחת", "אמר", "רבי", "שמעון", "מה", "טעם", "מפני", "שיכול", "לחזור", "ולהודות"]

def words : List String := paragraph9 ++ paragraph10
abbrev liable (sworeHimself answeredAmen : Bool) := sworeHimself || answeredAmen
abbrev liabilities (denials : Nat) : Nat := denials

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 47).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (s a : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 21).take 7 = ["משביעך", "אני", "ואמר", "אמן", "הרי", "זה", "חייב"]) ∧
    (liable s a = false ↔ (s = false ∧ a = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 28).take 4 = ["השביע", "עליו", "חמש", "פעמים"]) ∧
    (liabilities 5 = 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DepositOathFiveTimes
