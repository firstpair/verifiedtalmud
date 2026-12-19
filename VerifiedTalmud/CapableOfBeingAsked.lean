import VerifiedTalmud.Catalog
/-! 29a:10. The flag says whether it can be asked. Pure. -/
namespace Talmud.CapableOfBeingAsked
open Catalog

def words : List String := ["אלא", "לאו", "שמע", "מינה", "כאן", "שיש", "בו", "דעת", "לישאל", "כאן", "שאין", "בו", "דעת", "לישאל"]

abbrev pure5379 (askable : Bool) : Bool := !askable

theorem textualCase  :
    ((words.drop 4).take 5 = ["כאן", "שיש", "בו", "דעת", "לישאל"]) ∧
    (pure5379 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 5 = ["כאן", "שאין", "בו", "דעת", "לישאל"]) ∧
    (pure5379 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CapableOfBeingAsked
