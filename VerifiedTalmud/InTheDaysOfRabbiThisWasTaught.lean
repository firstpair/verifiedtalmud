import VerifiedTalmud.Catalog
/-! 33b:1. The first flag marks the era of Rabbi Yehuda HaNasi, the second the first clause of the baraita. It was taught in his days, and all left the Mishna for Talmud. The flags mark running to the Mishna and to the Talmud first. He taught: always run to the Mishna more than to the Talmud. -/
namespace Talmud.InTheDaysOfRabbiThisWasTaught
open Catalog

def words : List String := ["בימי", "רבי", "נשנית", "משנה", "זו", "שבקו", "כולא", "עלמא", "מתניתין", "ואזלו", "בתר", "גמרא", "הדר", "דרש", "להו", "ולעולם", "הוי", "רץ", "למשנה", "יותר", "מן", "הגמרא"]

abbrev taughtThen (rabbiEra baraitaFirst : Bool) : Bool := rabbiEra && baraitaFirst
abbrev runTo (mishna gemara : Bool) : Bool := mishna && !gemara

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 1).take 1 = ["רבי"]) else
  false

theorem textualCase (r b : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 5 = ["בימי", "רבי", "נשנית", "משנה", "זו"]) ∧
    (taughtThen r b = true ↔ r = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases b <;> decide

theorem consequence (m g : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 15).take 7 = ["ולעולם", "הוי", "רץ", "למשנה", "יותר", "מן", "הגמרא"]) ∧
    (runTo m g = true ↔ m = true ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases g <;> decide

end Talmud.InTheDaysOfRabbiThisWasTaught
