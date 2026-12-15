import VerifiedTalmud.Catalog
/-! 31b:5–6. The first flag marks a person who wanted the water on the produce, the second produce that got wet. His hands are pure without intent, and the fruit is not made susceptible to impurity. His hands are pure, and the fruit is made susceptible because he wanted the water. -/
namespace Talmud.FruitInTheChannelAndRinsedHands
open Catalog

def paragraph5 : List String := ["אלא", "חולין", "דלא", "בעי", "כוונה", "מיהא", "מנלן", "דתנן", "פירות", "שנפלו", "לתוך", "אמת", "המים", "ופשט", "מי", "שידיו", "טמאות", "ונטלן", "ידיו", "טהורות", "ופירות", "אינן", "בכי", "יותן"]
def paragraph6 : List String := ["ואם", "בשביל", "שיודחו", "ידיו", "טהורות", "ופירות", "בכי", "יותן"]

def words : List String := paragraph5 ++ paragraph6
abbrev kiYuttan (wantedWater wet : Bool) : Bool := wantedWater && wet

theorem textualCase (w : Bool) :
    ((words.drop 17).take 7 = ["ונטלן", "ידיו", "טהורות", "ופירות", "אינן", "בכי", "יותן"]) ∧
    (kiYuttan false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    ((words.drop 24).take 4 = ["ואם", "בשביל", "שיודחו", "ידיו"]) ∧
    (kiYuttan true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FruitInTheChannelAndRinsedHands
