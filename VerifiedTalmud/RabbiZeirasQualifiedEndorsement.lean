import VerifiedTalmud.Catalog
/-! 27a:6. The first coordinate records support for Rabbi Shimon’s position. The second records a definitive ruling. Limit the comparison to the two formulations in the exchange. -/
namespace Talmud.RabbiZeirasQualifiedEndorsement
open Catalog

def words : List String := ["אמר", "מאן", "דהוא", "אזכי", "ואסק", "להתם", "ואגמרה", "לשמעתא", "מפומיה", "דמרה", "כי", "סליק", "להתם", "אשכחיה", "לר'", "זירא", "א\"ל", "אמר", "מר", "הלכה", "כרבי", "שמעון", "א\"ל", "לא", "אנא", "מסתברא", "אמרי"]

inductive Claim where | ruling | plausible deriving DecidableEq
abbrev stance (c : Claim) := (true, decide (c = .ruling))

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 14).take 2 = ["לר'", "זירא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 20).take 2 = ["כרבי", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 17).take 5 = ["אמר", "מר", "הלכה", "כרבי", "שמעון"] ∧
     (words.drop 23).take 4 = ["לא", "אנא", "מסתברא", "אמרי"]) ∧
    ((stance .ruling).1 = (stance .plausible).1 ∧ (stance .ruling).2 ≠ (stance .plausible).2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Claim) :
    (inPassage «rav-zera» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 23).take 4 = ["לא", "אנא", "מסתברא", "אמרי"]) ∧
    (stance c = (true,false) ↔ c = .plausible) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.RabbiZeirasQualifiedEndorsement
