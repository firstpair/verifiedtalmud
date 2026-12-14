import VerifiedTalmud.Catalog
/-! 63b:13. The first number is the surplus found in the borrowed coins, the second the amount by which a person might miscount. Rav Nahman ruled just before that a surplus within that margin must be returned; the Gemara asks what that margin is. With the same numbers: Rav Aha son of Rav Yosef gives the margin in the next paragraph, outside this section. Whatever margin he sets, a surplus beyond it is a gift. He is left unnamed because it is not settled that he is the catalog’s Rav Aha bar Yosef. -/
namespace Talmud.SurplusWithinTheMarginOfError
open Catalog

def words : List String := ["היכי", "דמי", "בכדי", "שהדעת", "טועה", "אמר", "רב", "אחא", "בריה", "דרב", "יוסף"]

abbrev mustReturn (surplus margin : Nat) : Bool := decide (surplus ≤ margin)

theorem textualCase (s k : Nat) :
    ((words.drop 0).take 5 = ["היכי", "דמי", "בכדי", "שהדעת", "טועה"]) ∧
    (mustReturn s (s + k) = true) := by
  refine ⟨by decide, ?_⟩
  simp [mustReturn]

theorem consequence (m : Nat) :
    ((words.drop 5).take 6 = ["אמר", "רב", "אחא", "בריה", "דרב", "יוסף"]) ∧
    (mustReturn (m + 1) m = false) := by
  refine ⟨by decide, ?_⟩
  simp [mustReturn]

end Talmud.SurplusWithinTheMarginOfError
