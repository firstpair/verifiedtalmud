import VerifiedTalmud.Catalog
/-! 120a:20–21. The flag marks matza that was dissolved. The Torah says “bread of affliction”, and dissolved matza is not bread, so he does not fulfill it. The first flag marks eating, the second drinking it dissolved. Reish Lakish reads “soul” to include one who drinks, so drinking alone suffices. -/
namespace Talmud.MeltedLeavenAndTheDrinker
open Catalog

def paragraph20 : List String := ["בשלמא", "אם", "מצה", "היא", "אין", "אדם", "יוצא", "בה", "ידי", "חובתו", "בפסח", "(דברים", "טז,", "ג)", "לחם", "עוני", "אמר", "רחמנא", "והאי", "לאו", "לחם", "עוני", "הוא", "אלא", "אם", "חמץ", "הוא", "ענוש", "כרת", "אכילה", "כתיבא", "ביה"]
def paragraph21 : List String := ["אמר", "ריש", "לקיש", "אמר", "קרא", "(שמות", "יב,", "טז)", "נפש", "לרבות", "את", "השותה"]

def words : List String := paragraph20 ++ paragraph21
abbrev fulfillsMatza (dissolved : Bool) : Bool := !dissolved
abbrev liableKaret (eaten drankDissolved : Bool) : Bool := eaten || drankDissolved

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 32).take 3 = ["אמר", "ריש", "לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 18).take 5 = ["והאי", "לאו", "לחם", "עוני", "הוא"]) ∧
    (fulfillsMatza true = false ∧ fulfillsMatza false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 40).take 4 = ["נפש", "לרבות", "את", "השותה"]) ∧
    (liableKaret e true = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.MeltedLeavenAndTheDrinker
