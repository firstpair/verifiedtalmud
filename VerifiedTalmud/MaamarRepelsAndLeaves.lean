import VerifiedTalmud.Catalog
/-! 29b:4–5. The second flag marks a complete repelling. The version denies it, so something of the bond remains. The author of the statement is abbreviated and not linked. If the repelling were complete the brothers could act beforehand. With an incomplete repelling only keeping after the fact is allowed, which is what the wording says. Rabbi Avin, who argues this, is not linked. -/
namespace Talmud.MaamarRepelsAndLeaves
open Catalog

def paragraph4 : List String := ["רב", "אשי", "מתני", "הכי", "אמר", "ר\"א", "לא", "תימא", "מאמר", "לב\"ש", "דחי", "דחייה", "גמורה", "וצרתה", "חליצה", "נמי", "לא", "בעיא", "אלא", "דוחה", "ומשייר", "הוא"]
def paragraph5 : List String := ["א\"ר", "אבין", "אף", "אנן", "נמי", "תנינא", "ב\"ש", "אומרים", "יקיימו", "יקיימו", "אין", "לכתחלה", "לא", "ואי", "ס\"ד", "מאמר", "לב\"ש", "דוחה", "דחייה", "גמורה", "זה", "יעשה", "מאמר", "וידחה", "וזה", "יעשה", "מאמר", "וידחה", "ואלא", "הא", "קתני", "בש\"א", "אשתו", "עמו", "והלזו", "תצא", "משום", "אחות", "אשה"]

def words : List String := paragraph4 ++ paragraph5
abbrev rivalFreeOfHalitza (maamar complete : Bool) := maamar && complete
abbrev allowed (complete beforehand : Bool) := complete || !beforehand

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 19).take 3 = ["דוחה", "ומשייר", "הוא"]) ∧
    (rivalFreeOfHalitza m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 31).take 4 = ["יקיימו", "אין", "לכתחלה", "לא"]) ∧
    (allowed false b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.MaamarRepelsAndLeaves
