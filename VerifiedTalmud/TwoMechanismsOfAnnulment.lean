import VerifiedTalmud.Catalog
/-! 48b:5–6. In the forced betrothal case, true selects money and false intercourse. Model the challenge before the reply. Rav Ashi’s answer reclassifies the act as nonmarital. Distinguish that response from Mar bar Rav Ashi’s initial ruling. -/
namespace Talmud.TwoMechanismsOfAnnulment
open Catalog

def paragraph5 : List String := ["מר", "בר", "רב", "אשי", "אמר", "באשה", "ודאי", "קדושין", "לא", "הוו", "הוא", "עשה", "שלא", "כהוגן", "לפיכך", "עשו", "עמו", "שלא", "כהוגן", "ואפקעינהו", "רבנן", "לקידושיה", "מיניה"]
def paragraph6 : List String := ["אמר", "ליה", "רבינא", "לרב", "אשי", "תינח", "דקדיש", "בכספא", "קדיש", "בביאה", "מאי", "איכא", "למימר", "אמר", "ליה", "שויוה", "רבנן", "לבעילתו", "בעילת", "זנות"]

def words : List String := paragraph5 ++ paragraph6
abbrev annulled (money expropriate reclassify : Bool) := if money then expropriate else reclassify

def inPassage (p : Person) : Bool :=
  if p = «mar-b-rav-ashi» then decide ((words.drop 0).take 4 = ["מר", "בר", "רב", "אשי"]) else
  if p = «rav-ashi» then decide ((words.drop 26).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 0).take 10 = ["מר", "בר", "רב", "אשי", "אמר", "באשה", "ודאי", "קדושין", "לא", "הוו"] ∧
     (words.drop 28).take 8 = ["תינח", "דקדיש", "בכספא", "קדיש", "בביאה", "מאי", "איכא", "למימר"]) ∧
    (annulled m true false = false ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (x r : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 23).take 5 = ["אמר", "ליה", "רבינא", "לרב", "אשי"] ∧
     (words.drop 38).take 5 = ["שויוה", "רבנן", "לבעילתו", "בעילת", "זנות"]) ∧
    ((annulled true x r = true ∧ annulled false x r = true) ↔ x = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases r <;> decide

end Talmud.TwoMechanismsOfAnnulment
