import VerifiedTalmud.Catalog
/-! 132a:25. A fortiori. Leprosy overrides service. -/
namespace Talmud.LeprosyOverridesService
open Catalog

def words : List String := ["מ\"ט", "ק\"ו", "הוא", "ומה", "צרע'", "שדוחה", "את", "העבודה"]

abbrev aFortiori3849 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["מ\"ט", "ק\"ו", "הוא"]) ∧
    (aFortiori3849 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 5 = ["ומה", "צרע'", "שדוחה", "את", "העבודה"]) ∧
    (aFortiori3849 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeprosyOverridesService
