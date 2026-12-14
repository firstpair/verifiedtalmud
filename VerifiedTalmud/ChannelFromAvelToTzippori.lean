import VerifiedTalmud.Catalog
/-! 87a:12–13. The precedent bears on a channel with both minimum dimensions. The reply gives ten handbreadths of depth and four of width as the measures the channel did not have. -/
namespace Talmud.ChannelFromAvelToTzippori
open Catalog

def paragraph12 : List String := ["אמר", "רבי", "יהודה", "מעשה", "באמת", "המים", "שהיתה", "באה", "מאבל", "לצפורי", "והיו", "ממלאין", "הימנה", "בשבת", "על", "פי", "הזקנים"]
def paragraph13 : List String := ["אמרו", "לו", "משם", "ראייה", "מפני", "שלא", "היתה", "עמוקה", "י'", "טפחים", "ורוחבה", "ד'"]

def words : List String := paragraph12 ++ paragraph13
abbrev fullChannel (deepTen wideFour : Bool) := deepTen && wideFour

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 4 = ["אמר", "רבי", "יהודה", "מעשה"]) else
  false

theorem textualCase (d w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 7 = ["והיו", "ממלאין", "הימנה", "בשבת", "על", "פי", "הזקנים"]) ∧
    (fullChannel d w = true ↔ d = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases w <;> decide

theorem consequence (d w : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 21).take 4 = ["מפני", "שלא", "היתה", "עמוקה"]) ∧
    (d < 10 ∨ w < 4 → ¬ (10 ≤ d ∧ 4 ≤ w)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ChannelFromAvelToTzippori
