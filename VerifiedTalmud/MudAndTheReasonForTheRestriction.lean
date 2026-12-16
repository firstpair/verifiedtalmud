import VerifiedTalmud.Catalog
/-! 147b:14. The gloss explains the restriction through a risk of slipping. Each flag represents a possible step in that explanation. Removing the mud removes this particular ground. The aligned account mentions bathing and wringing clothes. Treat either risk after slipping as sufficient for concern, without asserting that either event must occur. -/
namespace Talmud.MudAndTheReasonForTheRestriction
open Catalog

def words : List String := ["אין", "יורדין", "לקורדימא", "וכו':", "מאי", "טעמא", "משום", "פיקא:"]

abbrev concern886 (mud slip bathe wring : Bool) := mud && slip && (bathe || wring)

theorem textualCase (slip bathe wring : Bool) :
    ((words.drop 0).take 3 = ["אין", "יורדין", "לקורדימא"]) ∧
    (concern886 false slip bathe wring = false) := by
  refine ⟨by decide, ?_⟩
  cases slip <;> cases bathe <;> cases wring <;> decide

theorem consequence (b w : Bool) :
    ((words.drop 4).take 4 = ["מאי", "טעמא", "משום", "פיקא:"]) ∧
    (concern886 true true b w = false ↔ b = false ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases w <;> decide

end Talmud.MudAndTheReasonForTheRestriction
