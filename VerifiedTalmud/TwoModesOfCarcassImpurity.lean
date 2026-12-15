import VerifiedTalmud.Catalog
import VerifiedTalmud.BirdLawFoundInAVerse
/-! 27b:2–3. False selects contact or carrying. True selects impurity of garments at swallowing. Restrict the comparison to the carcasses in this baraita. Model the two thresholds in the discussion by one and two respectively. Both are positive, illustrating the restriction by zot. -/
namespace Talmud.TwoModesOfCarcassImpurity
open Catalog

def paragraph2 : List String := ["והאי", "תנא", "מייתי", "לה", "מהכא", "דתניא", "(ויקרא", "יא,", "מו)", "זאת", "תורת", "הבהמה", "והעוף", "וכי", "באיזו", "תורה", "שוותה", "בהמה", "לעוף", "ועוף", "לבהמה", "בהמה", "מטמאה", "במגע", "ובמשא", "עוף", "אינו", "מטמא", "במגע", "ובמשא", "עוף", "מטמא", "בגדים", "אבית", "הבליעה", "בהמה", "אינה", "מטמאה", "בגדים", "אבית", "הבליעה"]
def paragraph3 : List String := ["באיזו", "תורה", "שוותה", "בהמה", "לעוף", "ועוף", "לבהמה", "לומר", "לך", "מה", "בהמה", "בשחיטה", "אף", "עוף", "בשחיטה", "אי", "מה", "להלן", "ברוב", "שנים", "אף", "כאן", "ברוב", "שנים", "ת\"ל", "זאת"]

def words : List String := paragraph2 ++ paragraph3
abbrev transmits (bird swallowing : Bool) := bird == swallowing
abbrev threshold (bird : Bool) : Nat := if bird then 1 else 2

abbrev parallelWords := (words.drop 6).take 35

theorem textualCase (s : Bool) :
    ((words.drop 21).take 9 = ["בהמה", "מטמאה", "במגע", "ובמשא", "עוף", "אינו", "מטמא", "במגע", "ובמשא"] ∧
     (words.drop 30).take 11 = ["עוף", "מטמא", "בגדים", "אבית", "הבליעה", "בהמה", "אינה", "מטמאה", "בגדים", "אבית", "הבליעה"] ∧
     parallelWords = ((Talmud.BirdLawFoundInAVerse.paragraph8).drop 0).take 35) ∧
    (transmits true s ≠ transmits false s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (n : Nat) :
    ((words.drop 50).take 6 = ["מה", "בהמה", "בשחיטה", "אף", "עוף", "בשחיטה"] ∧
     (words.drop 56).take 11 = ["אי", "מה", "להלן", "ברוב", "שנים", "אף", "כאן", "ברוב", "שנים", "ת\"ל", "זאת"]) ∧
    ((threshold true ≤ n ∧ n < threshold false) ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  change (1 ≤ n ∧ n < 2) ↔ n = 1; omega

end Talmud.TwoModesOfCarcassImpurity
