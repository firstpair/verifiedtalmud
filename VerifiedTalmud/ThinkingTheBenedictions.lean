import VerifiedTalmud.Catalog
/-! 3:4:2. The preceding mishna distinguishes thought from recitation. The answer supplies the benedictions as the object of thought. In the silent case the distinction requires thought without speech. Both cases omit speech. Only the one with mental attention to the benedictions satisfies the description. This does not resolve the later dispute about audible Shema. -/
namespace Talmud.ThinkingTheBenedictions
open Catalog

def words : List String := ["הלכה:", "מַהוּ", "מְהַרהֵר", "בְּרָכוֹת."]

abbrev practice1015 (thought spoken : Bool) := thought && !spoken

theorem textualCase (t s : Bool) :
    ((words.drop 1).take 3 = ["מַהוּ", "מְהַרהֵר", "בְּרָכוֹת."]) ∧
    (practice1015 t s = true ↔ t = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

theorem consequence  :
    ((words.drop 2).take 2 = ["מְהַרהֵר", "בְּרָכוֹת."]) ∧
    (practice1015 true false = true ∧ practice1015 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThinkingTheBenedictions
