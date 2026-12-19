import VerifiedTalmud.Catalog
/-! 26a:16–17. Essential part. For her sake. -/
namespace Talmud.WrittenForHerSake
open Catalog

def paragraph16 : List String := ["שנאמר", "וכתב", "לה:", "והא", "כי", "כתיב", "לה", "אתורף", "הוא", "דכתיב"]
def paragraph17 : List String := ["אלא", "אימא", "משום", "שנאמר", "וכתב", "לה", "לשמה"]

def words : List String := paragraph16 ++ paragraph17
abbrev lishma4890 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 7 = ["והא", "כי", "כתיב", "לה", "אתורף", "הוא", "דכתיב"]) ∧
    (lishma4890 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 7 = ["אלא", "אימא", "משום", "שנאמר", "וכתב", "לה", "לשמה"]) ∧
    (lishma4890 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WrittenForHerSake
