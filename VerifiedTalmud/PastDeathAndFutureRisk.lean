import VerifiedTalmud.Catalog
/-! 28a:18. Rava distinguishes two temporal concerns on 28b. The ordinary permission to eat teruma relies on continued life. The predicate isolates the concern about an impending death. With this stipulation future death can make the present hour significant even while the husband is alive. -/
namespace Talmud.PastDeathAndFutureRisk
open Catalog

def words : List String := ["רבא", "אמר"]

abbrev concern216 (future stipulated : Bool) := future && stipulated

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["רבא", "אמר"]) ∧
    (concern216 false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["רבא", "אמר"]) ∧
    (concern216 f true = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.PastDeathAndFutureRisk
