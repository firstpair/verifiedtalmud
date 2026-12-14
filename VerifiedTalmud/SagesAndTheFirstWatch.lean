import VerifiedTalmud.Catalog
/-! 4a:19. Hours are counted from nightfall in a twelve-hour night. The Sages say until midnight, the sixth hour; the flag says Rabbi Eliezer’s end of the first watch is followed, taken as the fourth hour on the reading of three watches. If they followed Rabbi Eliezer, they would end at the first watch, before midnight; the flag says his view is followed. -/
namespace Talmud.SagesAndTheFirstWatch
open Catalog

def words : List String := ["וחכ\"א", "עד", "חצות:", "חכמים", "כמאן", "סבירא", "להו", "אי", "כרבי", "אליעזר", "סבירא", "להו", "לימרו", "כרבי", "אליעזר"]

abbrev firstWatchEnd : Nat := 4
abbrev shemaDeadline (followsEliezer : Bool) : Nat := if followsEliezer then firstWatchEnd else 6

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 8).take 3 = ["כרבי", "אליעזר", "סבירא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 3 = ["וחכ\"א", "עד", "חצות:"]) ∧
    (shemaDeadline false = 6 ∧ shemaDeadline e ≤ 6) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 7).take 8 = ["אי", "כרבי", "אליעזר", "סבירא", "להו", "לימרו", "כרבי", "אליעזר"]) ∧
    (shemaDeadline e = 6 ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.SagesAndTheFirstWatch
