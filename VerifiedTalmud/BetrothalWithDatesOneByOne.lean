import VerifiedTalmud.Catalog
/-! 46a:5. Values are counted in half-perutot, so a peruta is 2. A separate formula for each date requires one of them to be worth a peruta; one formula over all of them adds their values. The dates do not accumulate, so each is judged alone, as with separate formulas: she is betrothed only if one of them is worth a peruta. -/
namespace Talmud.BetrothalWithDatesOneByOne
open Catalog

def words : List String := ["מתני׳", "האומר", "לאשה", "התקדשי", "לי", "בתמרה", "זו", "התקדשי", "לי", "בזו", "אם", "יש", "באחת", "מהן", "שוה", "פרוטה", "מקודשת", "ואם", "לאו", "אינה", "מקודשת", "בזו", "ובזו", "ובזו", "אם", "יש", "שוה", "פרוטה", "בכולן", "מקודשת", "ואם", "לאו", "אינה", "מקודשת", "היתה", "אוכלת", "ראשונה", "ראשונה", "אינה", "מקודשת", "עד", "שיהא", "באחת", "מהן", "שוה", "פרוטה"]

abbrev separate (a b : Nat) : Bool := decide (a ≥ 2) || decide (b ≥ 2)
abbrev combined (a b : Nat) : Bool := decide (a + b ≥ 2)

theorem textualCase  :
    ((words.drop 3).take 7 = ["התקדשי", "לי", "בתמרה", "זו", "התקדשי", "לי", "בזו"]) ∧
    (separate 1 1 = false ∧ combined 1 1 = true ∧ separate 2 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 34).take 6 = ["היתה", "אוכלת", "ראשונה", "ראשונה", "אינה", "מקודשת"]) ∧
    (separate 1 1 = false ∧ separate 1 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BetrothalWithDatesOneByOne
