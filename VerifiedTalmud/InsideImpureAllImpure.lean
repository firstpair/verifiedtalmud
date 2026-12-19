import VerifiedTalmud.Catalog
/-! 52b:1. The flag says whether the inside is impure. All impure. -/
namespace Talmud.InsideImpureAllImpure
open Catalog

def words : List String := ["תוכו", "ואוגנו", "ואזנו", "וידיו", "טהורין", "נטמא", "תוכו", "נטמא", "כולו"]

abbrev impure3728 (inside : Bool) : Bool := inside

theorem textualCase  :
    ((words.drop 0).take 5 = ["תוכו", "ואוגנו", "ואזנו", "וידיו", "טהורין"]) ∧
    (impure3728 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["נטמא", "תוכו", "נטמא", "כולו"]) ∧
    (impure3728 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InsideImpureAllImpure
