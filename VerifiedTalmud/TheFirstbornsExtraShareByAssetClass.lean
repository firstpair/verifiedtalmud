import VerifiedTalmud.Catalog
/-! 51b:12. Use ordinary-share units for each class separately. Held denotes property already possessed by the father, growth subsequent appreciation and due a receivable. The extra portion does not double any of the three excluded components. Nonnegativity makes each vanish if the total doubles. -/
namespace Talmud.TheFirstbornsExtraShareByAssetClass
open Catalog

def words : List String := ["מתני׳", "הבכור", "נוטל", "פי", "שנים", "בנכסי", "האב", "ואינו", "נוטל", "פי", "שנים", "בנכסי", "האם", "ואינו", "נוטל", "בשבח", "ולא", "בראוי", "כבמוחזק"]

abbrev ordinary77 (held maternal growth due : Nat) := held + maternal + growth + due
abbrev first77 (held maternal growth due : Nat) := 2*held + maternal + growth + due

theorem textualCase (h m g d : Nat) :
    ((words.drop 1).take 12 = ["הבכור", "נוטל", "פי", "שנים", "בנכסי", "האב", "ואינו", "נוטל", "פי", "שנים", "בנכסי", "האם"] ∧
     (words.drop 13).take 6 = ["ואינו", "נוטל", "בשבח", "ולא", "בראוי", "כבמוחזק"]) ∧
    (first77 h m g d - ordinary77 h m g d = h) := by
  refine ⟨by decide, ?_⟩
  unfold first77 ordinary77
  omega

theorem consequence (h m g d : Nat) :
    ((words.drop 7).take 12 = ["ואינו", "נוטל", "פי", "שנים", "בנכסי", "האם", "ואינו", "נוטל", "בשבח", "ולא", "בראוי", "כבמוחזק"]) ∧
    (first77 h m g d = 2 * ordinary77 h m g d ↔ m = 0 ∧ g = 0 ∧ d = 0) := by
  refine ⟨by decide, ?_⟩
  unfold first77 ordinary77
  omega

end Talmud.TheFirstbornsExtraShareByAssetClass
