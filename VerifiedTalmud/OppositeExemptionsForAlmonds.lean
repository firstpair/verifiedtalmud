import VerifiedTalmud.Catalog
/-! 25b:5. Compare liability for tithes at a fixed stage of development. The two exemptions alone leave open a stage at which neither is liable. Require at least one liability separately. -/
namespace Talmud.OppositeExemptionsForAlmonds
open Catalog

def words : List String := ["מתני׳", "החייב", "בשקדים", "המרים", "פטור", "במתוקים", "החייב", "במתוקים", "פטור", "במרים:"]

abbrev compatible2048 (bitter sweet : Bool) := !(bitter && sweet)

theorem textualCase (s : Bool) :
    ((words.drop 1).take 5 = ["החייב", "בשקדים", "המרים", "פטור", "במתוקים"]) ∧
    (compatible2048 true s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (b s : Bool) :
    ((words.drop 6).take 4 = ["החייב", "במתוקים", "פטור", "במרים:"]) ∧
    (compatible2048 b s = true ∧ (b = true ∨ s = true) ↔ b ≠ s) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

end Talmud.OppositeExemptionsForAlmonds
