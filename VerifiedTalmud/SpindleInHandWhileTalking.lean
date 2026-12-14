import VerifiedTalmud.Catalog
/-! 14b:3–4. The flags mark pleading for her husband and asking David to remember her. She did both at once, hinting that he should marry her if her husband died. Abigail is named in the surrounding passage, not in this sentence. The flags mark a woman talking and holding the spindle. While engaged in one thing she already advances another. -/
namespace Talmud.SpindleInHandWhileTalking
open Catalog

def paragraph3 : List String := ["(שמואל", "א", "כה,", "כט)", "והיתה", "נפש", "אדוני", "צרורה", "בצרור", "החיים", "כי", "הוות", "מיפטרא", "מיניה", "אמרה", "ליה", "(שמואל", "א", "כה,", "לא)", "והטיב", "ה'", "לאדוני", "וזכרת", "את", "אמתך"]
def paragraph4 : List String := ["אמר", "רב", "נחמן", "היינו", "דאמרי", "אינשי", "איתתא", "בהדי", "שותא", "פילכא", "איכא", "דאמרי", "שפיל", "ואזיל", "בר", "אווזא", "ועינוהי", "מיטייפי"]

def words : List String := paragraph3 ++ paragraph4
abbrev remembered (pleadsForHusband asksToBeRemembered : Bool) := pleadsForHusband && asksToBeRemembered
abbrev twoAtOnce (talking spinning : Bool) := talking && spinning

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 27).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 23).take 3 = ["וזכרת", "את", "אמתך"]) ∧
    (remembered true true = true ∧ remembered p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 32).take 4 = ["איתתא", "בהדי", "שותא", "פילכא"]) ∧
    (twoAtOnce true true = true ∧ twoAtOnce t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SpindleInHandWhileTalking
