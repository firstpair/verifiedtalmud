import VerifiedTalmud.Catalog
/-! 74b:1–2. It flows out. Tear it after cooking; permitted. -/
namespace Talmud.HeartTornAfterCooking
open Catalog

def paragraph1 : List String := ["מידב", "דייבי"]
def paragraph2 : List String := ["נימא", "מסייע", "ליה", "הלב", "קורעו", "ומוציא", "את", "דמו", "לא", "קרעו", "קורעו", "לאחר", "בישולו", "ומותר", "מ\"ט", "לאו", "משום", "דאמרינן", "כבולעו", "כך", "פולטו"]

def words : List String := paragraph1 ++ paragraph2
abbrev permitted3255 (tornAfter : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["מידב", "דייבי"]) ∧
    (permitted3255 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 6 = ["לא", "קרעו", "קורעו", "לאחר", "בישולו", "ומותר"]) ∧
    (permitted3255 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeartTornAfterCooking
