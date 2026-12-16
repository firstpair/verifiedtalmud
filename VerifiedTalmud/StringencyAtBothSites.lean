import VerifiedTalmud.Catalog
/-! 62b:25. As explained on 63a the proposed prohibition on spitting follows the shoe analogy on the Temple Mount and the shortcut analogy in the synagogue. The challenger’s proposal changes the result only for the synagogue. This is a question rather than the final decision. -/
namespace Talmud.StringencyAtBothSites
open Catalog

def words : List String := ["אמר", "ליה", "אנא", "הכי", "קאמינא", "נימא", "הכא", "לחומרא", "והכא", "לחומרא"]

abbrev shoe560 (mount : Bool) := mount
abbrev strict560 (mount : Bool) := shoe560 mount || !mount

theorem textualCase (m : Bool) :
    ((words.drop 5).take 5 = ["נימא", "הכא", "לחומרא", "והכא", "לחומרא"]) ∧
    (strict560 m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    ((words.drop 5).take 5 = ["נימא", "הכא", "לחומרא", "והכא", "לחומרא"]) ∧
    (strict560 m ≠ shoe560 m ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.StringencyAtBothSites
