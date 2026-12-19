import VerifiedTalmud.Catalog
/-! 8a:5. As money. Exchange. -/
namespace Talmud.ExchangeNotAsMoney
open Catalog

def words : List String := ["ואידך", "ה\"ק", "בתורת", "כסף", "הוא", "נקנה", "ואין", "נקנה", "בתורת", "תבואה", "וכלים", "ומאי", "נינהו", "חליפין"]

abbrev money5009 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 4 = ["בתורת", "כסף", "הוא", "נקנה"]) ∧
    (money5009 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 3 = ["ומאי", "נינהו", "חליפין"]) ∧
    (money5009 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExchangeNotAsMoney
