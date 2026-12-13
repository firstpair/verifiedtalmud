import VerifiedTalmud.Catalog
/-! 1:3:2. Count the five words in Rabbi’s report before grouping any attributes. Explicitly test the consequences of losing the strength term. Yose son of Bun distinguishes the two Temples. -/
namespace Talmud.PriestQualities
open Catalog

def terms : List String := ["בְּנוֹי", "בְּכֹחַ", "בְעוֹשֶׁר", "בְחָכְמָה", "וּבְמַרְאֶה."]

def listed (p : Person) (w : String) := p = «rabi» ∧ w ∈ terms
def shorter := terms.erase "בְּכֹחַ"
theorem census : terms.Nodup ∧ terms.length = 5 ∧ shorter.length = 4 := by decide
theorem lost (w : String) : listed «rabi» w ∧ w ∉ shorter ↔ w = "בְּכֹחַ" := by
  simp [listed,shorter,terms]; grind
theorem independently (w : String) (h : listed «rabi» w) (ne : w ≠ "בְּכֹחַ") :
    w ∈ shorter := by
  apply Classical.byContradiction; intro u; exact ne ((lost w).mp ⟨h,u⟩)

end Talmud.PriestQualities
