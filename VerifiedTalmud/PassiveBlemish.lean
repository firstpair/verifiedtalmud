import VerifiedTalmud.Catalog
/-! 35a:7. Rava treats two expressions alike. -/
namespace Talmud.PassiveBlemish
open Catalog

def words : List String := ["אמר", "רבא", "מכדי", "ממילא", "הוא", "מה", "לי", "היה", "מה", "לי", "נעשה", "אלא", "נעשה", "נמי", "ממילא", "הוא", "ולא", "שנא:"]

def disputed (p : Person) := if p = «rava» then [words[7]!,words[10]!] else []
def gloss (p : Person) (s : String) := if s ∈ disputed p then words[14]? else none
theorem shared : disputed «rava» = ["היה","נעשה"] ∧ gloss «rava» "היה" = gloss «rava» "נעשה" ∧
    words[3]? = words[14]? := by decide
theorem range (s : String) : gloss «rava» s = some "ממילא" ↔ s = "היה" ∨ s = "נעשה" := by
  unfold gloss
  rw [shared.1]
  have e : words[14]? = some "ממילא" := by decide
  simp [e]
  grind

end Talmud.PassiveBlemish
