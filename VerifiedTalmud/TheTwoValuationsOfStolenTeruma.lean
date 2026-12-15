import VerifiedTalmud.Catalog
/-! 54a:19. Ravina’s report uses the teruma price for each of two payments. The numbered identity is left open. Use ordinary value for one principal and a separately supplied fifth. Assume ordinary value is at least the teruma price. -/
namespace Talmud.TheTwoValuationsOfStolenTeruma
open Catalog

def words : List String := ["אמר", "רבינא", "אף", "אנן", "נמי", "תנינא", "הגונב", "תרומה", "ולא", "אכלה", "משלם", "תשלומי", "כפל", "דמי", "תרומה", "אכלה", "משלם", "שני", "קרנים", "וחומש", "קרן", "וחומש", "מן", "החולין", "והקרן", "דמי", "תרומה"]

abbrev unpaid (sacred ordinary extra : Nat) := sacred + ordinary + extra

theorem textualCase (s : Nat) :
    ((words.drop 0).take 15 = ["אמר", "רבינא", "אף", "אנן", "נמי", "תנינא", "הגונב", "תרומה", "ולא", "אכלה", "משלם", "תשלומי", "כפל", "דמי", "תרומה"]) ∧
    (s + s = 2*s) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s o e : Nat) :
    ((words.drop 15).take 12 = ["אכלה", "משלם", "שני", "קרנים", "וחומש", "קרן", "וחומש", "מן", "החולין", "והקרן", "דמי", "תרומה"]) ∧
    (s ≤ o → unpaid s o e - 2*s = (o-s) + e) := by
  refine ⟨by decide, ?_⟩
  unfold unpaid; omega

end Talmud.TheTwoValuationsOfStolenTeruma
