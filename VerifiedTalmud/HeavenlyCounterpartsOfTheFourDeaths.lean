import VerifiedTalmud.Catalog
/-! 37b:5–6. The four court deaths in order of severity, stoning, burning, the sword and strangling, are numbered 0 to 3; heaven sends a fall, fire, the government or drowning. The variable is any penalty number. He had a second sin liable to burning, and one liable to two deaths receives the harsher. Burning (1) is harsher than the sword (2). -/
namespace Talmud.HeavenlyCounterpartsOfTheFourDeaths
open Catalog

def paragraph5 : List String := ["מי", "שנתחייב", "סקילה", "או", "נופל", "מן", "הגג", "או", "חיה", "דורסתו", "מי", "שנתחייב", "שריפה", "או", "נופל", "בדליקה", "או", "נחש", "מכישו", "מי", "שנתחייב", "הריגה", "או", "נמסר", "למלכות", "או", "ליסטין", "באין", "עליו", "מי", "שנתחייב", "חנק", "או", "טובע", "בנהר", "או", "מת", "בסרונכי"]
def paragraph6 : List String := ["אמרי", "ההוא", "חטא", "אחריתי", "הוה", "ביה", "דאמר", "מר", "מי", "שנתחייב", "שתי", "מיתות", "ב\"ד", "נידון", "בחמורה:"]

def words : List String := paragraph5 ++ paragraph6
abbrev deathRank (penalty : Nat) : Nat := 4 - penalty
abbrev sentencedTo (first second : Nat) : Nat := if first ≤ second then first else second

theorem textualCase (k : Nat) :
    ((words.drop 0).take 7 = ["מי", "שנתחייב", "סקילה", "או", "נופל", "מן", "הגג"]) ∧
    (deathRank 0 = 4 ∧ deathRank (3 + k) ≤ 1) := by
  refine ⟨by decide, ?_⟩
  simp [deathRank] <;> (try split) <;> omega

theorem consequence (a : Nat) :
    ((words.drop 39).take 5 = ["ההוא", "חטא", "אחריתי", "הוה", "ביה"]) ∧
    (sentencedTo 2 1 = 1 ∧ sentencedTo 1 (2 + a) = 1) := by
  refine ⟨by decide, ?_⟩
  simp [sentencedTo] <;> (try split) <;> omega

end Talmud.HeavenlyCounterpartsOfTheFourDeaths
