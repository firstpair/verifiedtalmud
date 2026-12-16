import VerifiedTalmud.Catalog
/-! 32a:1. This test isolates the liability for an additional fifth when using teruma oil. Both purity states are included. The paid fifth takes the status of teruma. A new unwitting use of that payment creates a new liability. The flags refer to two distinct acts. -/
namespace Talmud.TheFifthThatBecomesTeruma
open Catalog

def words : List String := ["ואחד", "הסך", "אחד", "תרומה", "טמאה", "ואחד", "תרומה", "טהורה", "משלם", "חומש", "וחומשא", "דחומשא"]

abbrev fifth775 (unwitting _pure : Bool) := unwitting

theorem textualCase (p : Bool) :
    ((words.drop 0).take 10 = ["ואחד", "הסך", "אחד", "תרומה", "טמאה", "ואחד", "תרומה", "טהורה", "משלם", "חומש"]) ∧
    (fifth775 true p = true ∧ fifth775 true p = fifth775 true (!p)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a p b q : Bool) :
    ((words.drop 10).take 2 = ["וחומשא", "דחומשא"]) ∧
    ((fifth775 a p && fifth775 b q) = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases p <;> cases b <;> cases q <;> decide

end Talmud.TheFifthThatBecomesTeruma
