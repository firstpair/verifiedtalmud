import VerifiedTalmud.Catalog
/-! 6a:19. On 6b Rav explains that earlier testimony would return the mistaken dedication to ordinary status. The predicate records the timing required for the burning case. With distinct event times, the offering must have entered the service vessel before the witnesses testified. No conclusion about the earlier suitability of the offering is assumed. -/
namespace Talmud.WhenTheWitnessesCameForward
open Catalog

def words : List String := ["מתיב", "רב", "ואלו", "שמנחותיהן", "נשרפות"]

abbrev burned243 (sanctified testimony : Nat) := sanctified < testimony

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 1 = ["רב"]) else
  false

theorem textualCase (w s : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 5 = ["מתיב", "רב", "ואלו", "שמנחותיהן", "נשרפות"]) ∧
    (w < s → ¬ burned243 s w) := by
  refine ⟨by decide, ?_⟩
  unfold burned243
  omega

theorem consequence (s w : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 2).take 3 = ["ואלו", "שמנחותיהן", "נשרפות"]) ∧
    (burned243 s w → s + 1 ≤ w) := by
  refine ⟨by decide, ?_⟩
  unfold burned243
  omega

end Talmud.WhenTheWitnessesCameForward
