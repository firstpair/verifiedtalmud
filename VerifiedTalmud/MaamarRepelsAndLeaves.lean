import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 29b:4–5. The second flag marks a complete repelling. The version denies it, so something of the bond remains. If the repelling were complete the brothers could act beforehand. With an incomplete repelling only keeping after the fact is allowed, which is what the wording says. -/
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


def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((paragraph4.drop 4).take 2 = ["אמר", "ר\"א"]) else
  if p = «rabbi-avin-unspecified» then decide ((paragraph5.drop 0).take 2 = ["א\"ר", "אבין"]) else
  false

theorem textualCase (m : Bool) :
    (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-avin-unspecified» = true) ∧
    ((inPassage «rav-ashi» = true ∧
     (words.drop 19).take 3 = ["דוחה", "ומשייר", "הוא"]) ∧
    (rivalFreeOfHalitza m false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (b : Bool) :
    (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-avin-unspecified» = true) ∧
    ((inPassage «rav-ashi» = true ∧
     (words.drop 31).take 4 = ["יקיימו", "אין", "לכתחלה", "לא"]) ∧
    (allowed false b = true ↔ b = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.MaamarRepelsAndLeaves
