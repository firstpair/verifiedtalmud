import VerifiedTalmud.Catalog
/-! 6b:12–13. The flags mark the Rabbis’ view and that the field is an orchard. The first tanna allows the usual manner in every field; the Rabbis only in an orchard, and in a grain field in an unusual manner. The flags mark the Sabbatical Year and the intermediate days of a Festival. On the Festival one only seals the breach; in the Sabbatical Year one builds in the usual manner. -/
namespace Talmud.TrappingMolesAndSealingABreach
open Catalog

def paragraph12 : List String := ["מתני׳", "צדין", "את", "האישות", "ואת", "העכברים", "משדה", "האילן", "ומשדה", "הלבן", "כדרכו", "במועד", "ובשביעית", "וחכ\"א", "משדה", "האילן", "כדרכו", "ומשדה", "הלבן", "שלא", "כדרכו"]
def paragraph13 : List String := ["ומקרין", "את", "הפירצה", "במועד", "ובשביעית", "בונה", "כדרכו:"]

def words : List String := paragraph12 ++ paragraph13
abbrev usualManner (rabbisView orchard : Bool) : Bool := !rabbisView || orchard
abbrev buildUsual (sabbatical festival : Bool) : Bool := sabbatical && !festival

theorem textualCase (r o : Bool) :
    ((words.drop 13).take 8 = ["וחכ\"א", "משדה", "האילן", "כדרכו", "ומשדה", "הלבן", "שלא", "כדרכו"]) ∧
    (usualManner r o = true ↔ r = false ∨ o = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases o <;> decide

theorem consequence (s f : Bool) :
    ((words.drop 21).take 6 = ["ומקרין", "את", "הפירצה", "במועד", "ובשביעית", "בונה"]) ∧
    (buildUsual s f = true ↔ s = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

end Talmud.TrappingMolesAndSealingABreach
