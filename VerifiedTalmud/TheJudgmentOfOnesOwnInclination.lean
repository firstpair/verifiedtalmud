import VerifiedTalmud.Catalog
/-! 15b:4. The aligned reading continues Isaiah 28:6. Track judging one’s own impulse, truthful judgment and overcoming the impulse as separate requirements for the combined description. The battle image is explained as discussion of Torah. The gate image introduces scholars who come early and stay late. Compare their order within the exposition of Isaiah. -/
namespace Talmud.TheJudgmentOfOnesOwnInclination
open Catalog

def words : List String := ["ולרוח", "משפט", "זה", "הדן", "את", "יצרו", "וליושב", "על", "המשפט", "זה", "הדן", "דין", "אמת", "לאמתו", "ולגבורה", "זה", "המתגבר", "על", "יצרו", "משיבי", "מלחמה", "שנושאין", "ונותנין", "במלחמתה", "של", "תורה", "שערה", "[אלו", "ת\"ח]", "שמשכימין", "ומעריבין", "בבתי", "כנסיות", "ובבתי", "מדרשות"]

abbrev practice1679 (selfJudgment truthful resistance : Bool) := selfJudgment && truthful && resistance
def inPassage (p : Person) : Bool := [«isaiah»].contains p

theorem textualCase (t r : Bool) :
    (inPassage «isaiah» = true ∧
     (words.drop 0).take 6 = ["ולרוח", "משפט", "זה", "הדן", "את", "יצרו"] ∧
     (words.drop 14).take 5 = ["ולגבורה", "זה", "המתגבר", "על", "יצרו"]) ∧
    (practice1679 true t r = true ↔ t = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases r <;> decide

theorem consequence  :
    (inPassage «isaiah» = true ∧
     (words.drop 19).take 2 = ["משיבי", "מלחמה"]) ∧
    ((words.drop 19).take 2 = ["משיבי","מלחמה"] ∧ (words.drop 26).take 3 = ["שערה","[אלו","ת\"ח]"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheJudgmentOfOnesOwnInclination
