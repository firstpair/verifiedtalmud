import VerifiedTalmud.Catalog
/-! 170a:17–18. Distinguish the general rule about repayment from the instruction to produce both people named in a specific account of repayment. Model the outstanding request alone, without inferring loss of the case. Adding the first witness closes an outstanding request precisely when the second already testified and both had been named. -/
namespace Talmud.NappahaAndTwoNamedWitnesses
open Catalog

def paragraph17 : List String := ["כי", "הא", "דרב", "יצחק", "בר", "יוסף", "הוה", "מסיק", "ביה", "זוזי", "ברבי", "אבא", "אתא", "לקמיה", "דרבי", "יצחק", "נפחא", "אמר", "פרעתיך", "בפני", "פלוני", "ופלוני", "אמר", "ליה", "רבי", "יצחק", "יבואו", "פלוני", "ופלוני", "ויעידו", "אמר", "ליה", "אי", "לא", "אתו", "לא", "מהימנינא", "והא", "קיימא", "לן", "המלוה", "את", "חבירו", "בעדים", "אינו", "צריך", "לפרעו", "בעדים"]
def paragraph18 : List String := ["אמר", "ליה", "אנא", "בההיא", "כשמעתא", "דמר", "סבירא", "לי", "דאמר", "רבי", "אבא", "אמר", "רב", "אדא", "בר", "אהבה", "אמר", "רב", "האומר", "לחבירו", "פרעתיך", "בפני", "פלוני", "ופלוני", "צריך", "שיבואו", "פלוני", "ופלוני", "ויעידו", "[א\"ל]", "והא", "אמר", "רב", "גידל", "אמר", "רב", "הלכה", "כדברי", "רבן", "שמעון", "בן", "גמליאל", "ואף", "רבי", "לא"]

def words : List String := paragraph17 ++ paragraph18
def missing (identified a b : Bool) := identified && !(a && b)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-nappaha» then decide ((words.drop 15).take 2 = ["יצחק", "נפחא"]) else
  if p = «rav» then decide ((words.drop 64).take 3 = ["אמר", "רב", "האומר"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 86).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  if p = «rav-yitzhak-b-yosef» then decide ((words.drop 3).take 3 = ["יצחק", "בר", "יוסף"]) else
  false

theorem textualCase (n a b : Bool) :
    (inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-yitzhak-b-yosef» = true ∧
     (words.drop 40).take 8 = ["המלוה", "את", "חבירו", "בעדים", "אינו", "צריך", "לפרעו", "בעדים"] ∧
     (words.drop 18).take 4 = ["פרעתיך", "בפני", "פלוני", "ופלוני"] ∧
     (words.drop 72).take 5 = ["צריך", "שיבואו", "פלוני", "ופלוני", "ויעידו"]) ∧
    (missing n a b = true ↔ n = true ∧ (a = false ∨ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases a <;> cases b <;> decide

theorem consequence (n b : Bool) :
    (inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-yitzhak-b-yosef» = true ∧
     (words.drop 26).take 4 = ["יבואו", "פלוני", "ופלוני", "ויעידו"] ∧
     (words.drop 32).take 5 = ["אי", "לא", "אתו", "לא", "מהימנינא"]) ∧
    (missing n false b ≠ missing n true b ↔ n = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases b <;> decide

end Talmud.NappahaAndTwoNamedWitnesses
