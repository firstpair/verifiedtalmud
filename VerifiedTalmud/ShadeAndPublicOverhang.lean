import VerifiedTalmud.Catalog
/-! 48b:1. Compare the two after-the-fact outcomes away from a public overhang. Keep permission to act separate from purity. Public means that the branches encroach on the public way. -/
namespace Talmud.ShadeAndPublicOverhang
open Catalog

def words : List String := ["מתני׳", "לא", "ישב", "בצילה", "ואם", "ישב", "טהור", "ולא", "יעבור", "תחתיה", "ואם", "עבר", "טמא", "היתה", "גוזלת", "את", "הרבים", "ועבר", "תחתיה", "טהור:"]

inductive Act where | sitInShade | passUnder deriving DecidableEq
abbrev impure (a : Act) (publicWay : Bool) := a = .passUnder ∧ publicWay = false

theorem textualCase  :
    ((words.drop 1).take 6 = ["לא", "ישב", "בצילה", "ואם", "ישב", "טהור"] ∧
     (words.drop 7).take 6 = ["ולא", "יעבור", "תחתיה", "ואם", "עבר", "טמא"]) ∧
    (¬ impure .sitInShade false ∧ impure .passUnder false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Act) :
    ((words.drop 13).take 7 = ["היתה", "גוזלת", "את", "הרבים", "ועבר", "תחתיה", "טהור:"]) ∧
    ((impure a false ∧ ¬ impure a true) ↔ a = .passUnder) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ShadeAndPublicOverhang
