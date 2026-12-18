import VerifiedTalmud.Catalog
/-! 47a:6. The flag says whether a party is particular about equal value. He does not acquire. -/
namespace Talmud.ParticularAboutExchange
open Catalog

def words : List String := ["שמע", "מינה", "חליפין", "ומקפיד", "עליהן", "לא", "קנה"]

abbrev acquired2453 (particular : Bool) : Bool := !particular

theorem textualCase  :
    ((words.drop 0).take 3 = ["שמע", "מינה", "חליפין"]) ∧
    (acquired2453 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 4 = ["ומקפיד", "עליהן", "לא", "קנה"]) ∧
    (acquired2453 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ParticularAboutExchange
