import VerifiedTalmud.Catalog
/-! 89a:1–2. The flag says whether it is the mouth of the lamp. Half a log of oil. -/
namespace Talmud.PureGoldForTheMouth
open Catalog

def paragraph1 : List String := ["וליעבד", "זהב", "כל", "דהו", "קא", "משמע", "לן:"]
def paragraph2 : List String := ["חצי", "לוג", "שמן", "לתודה:"]

def words : List String := paragraph1 ++ paragraph2
abbrev pure3209 (mouth : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["וליעבד", "זהב", "כל", "דהו"]) ∧
    (pure3209 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 4 = ["חצי", "לוג", "שמן", "לתודה:"]) ∧
    (pure3209 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PureGoldForTheMouth
