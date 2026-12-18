import VerifiedTalmud.Catalog
/-! 12b:5. The flag says whether the knife moves back and forth. Only if it went and came. -/
namespace Talmud.BackAndForth
open Catalog

def words : List String := ["והא", "בעינן", "מוליך", "ומביא", "שהלכה", "ובאה", "כדרכה:"]

abbrev valid2743 (backAndForth : Bool) : Bool := backAndForth

theorem textualCase  :
    ((words.drop 0).take 4 = ["והא", "בעינן", "מוליך", "ומביא"]) ∧
    (valid2743 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["שהלכה", "ובאה", "כדרכה:"]) ∧
    (valid2743 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BackAndForth
