import VerifiedTalmud.Catalog
/-! 75b:7. Hold fixed the other conditions of inadvertent carrying out on Shabbat. An amount worth keeping and ordinarily kept suffices regardless of the carrier’s practice. Mixed cases remain unspecified. For an insignificant amount not normally kept, personal storage demonstrates significance for that person alone. Compare two carriers in otherwise identical circumstances. -/
namespace Talmud.TheOneWhoStoredTheItem
open Catalog

def words : List String := ["מתני׳", "ועוד", "כלל", "אחר", "אמרו", "כל", "הכשר", "להצניע", "ומצניעין", "כמוהו", "והוציאו", "בשבת", "חייב", "חטאת", "עליו", "וכל", "שאינו", "כשר", "להצניע", "ואין", "מצניעין", "כמוהו", "והוציאו", "בשבת", "אינו", "חייב", "אלא", "המצניעו:"]

abbrev storage854 (fit common stored : Bool) : Option Bool := if fit && common then some true else if !fit && !common then some stored else none

theorem textualCase (stored : Bool) :
    ((words.drop 5).take 10 = ["כל", "הכשר", "להצניע", "ומצניעין", "כמוהו", "והוציאו", "בשבת", "חייב", "חטאת", "עליו"]) ∧
    (storage854 true true stored = some true ∧ storage854 true false stored = none ∧ storage854 false true stored = none) := by
  refine ⟨by decide, ?_⟩
  cases stored <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 15).take 13 = ["וכל", "שאינו", "כשר", "להצניע", "ואין", "מצניעין", "כמוהו", "והוציאו", "בשבת", "אינו", "חייב", "אלא", "המצניעו:"]) ∧
    (storage854 false false a = some true ∧ storage854 false false b = some false ↔ a = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TheOneWhoStoredTheItem
