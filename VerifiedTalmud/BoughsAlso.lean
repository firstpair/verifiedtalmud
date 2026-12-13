import VerifiedTalmud.Catalog
/-! 12b:6. The force of the added word in Rav Ashi’s interpretation. -/
namespace Talmud.BoughsAlso
open Catalog

def words : List String := ["רב", "אשי", "אמר", "מאי", "אחר", "הנוף", "אף", "אחר", "הנוף:"]

def strict (p : Person) (base branch : Bool) := decide (p = «rav-ashi») && (base || branch)
theorem added : words.drop 6 = ["אף","אחר","הנוף:"] ∧
    strict «rav-ashi» true false = true ∧ strict «rav-ashi» false true = true := by decide
theorem extra (a b : Bool) : strict «rav-ashi» a b ≠ b ↔ a = true ∧ b = false := by
  cases a <;> cases b <;> decide

end Talmud.BoughsAlso
