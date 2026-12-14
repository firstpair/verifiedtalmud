import VerifiedTalmud.Catalog
/-! 77a:3. The first flag marks death by hunger, the second a harmful sun or cold already present at the binding. Exposure that will only arrive later counts as absent. The model covers the three cases in this paragraph. -/
namespace Talmud.BoundBeforeSunOrCold
open Catalog

def words : List String := ["אמר", "רבא", "כפתו", "ומת", "ברעב", "פטור", "ואמר", "רבא", "כפתו", "בחמה", "ומת", "בצינה", "ומת", "חייב", "סוף", "חמה", "לבא", "סוף", "צינה", "לבא", "פטור"]

abbrev liable (starved present : Bool) := !starved && present

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 4 = ["כפתו", "ומת", "ברעב", "פטור"]) ∧
    (liable true p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 14).take 7 = ["סוף", "חמה", "לבא", "סוף", "צינה", "לבא", "פטור"]) ∧
    (liable s p = true ↔ s = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

end Talmud.BoundBeforeSunOrCold
