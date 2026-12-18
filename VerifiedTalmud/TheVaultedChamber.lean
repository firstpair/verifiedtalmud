import VerifiedTalmud.Catalog
/-! 81b:2. The flags say whether he was flogged and whether he repeated the violation. No: he must have been flogged and then repeat. -/
namespace Talmud.TheVaultedChamber
open Catalog

def words : List String := ["מתני׳", "מי", "שלקה", "ושנה", "ב\"ד", "מכניסין", "אותו", "לכיפה", "ומאכילין", "אותו", "שעורין", "עד", "שכריסו", "מתבקעת:"]

abbrev chamber2376 (flogged repeated : Bool) : Bool := flogged && repeated

theorem textualCase (f r : Bool) :
    ((words.drop 1).take 7 = ["מי", "שלקה", "ושנה", "ב\"ד", "מכניסין", "אותו", "לכיפה"]) ∧
    (chamber2376 f r = true ↔ f = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases r <;> decide

theorem consequence  :
    ((words.drop 8).take 6 = ["ומאכילין", "אותו", "שעורין", "עד", "שכריסו", "מתבקעת:"]) ∧
    (chamber2376 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheVaultedChamber
