import VerifiedTalmud.Catalog
/-! 73a:10. The reconstructed exchange has an alternative attribution. Test the proposed entailment on the sages’ counterexample. -/
namespace Talmud.TereifaCounterexample
open Catalog

def words : List String := ["מאי", "קאמר", "אמר", "רבא", "ואמרי", "לה", "כדי", "חסורי", "מחסרא", "והכי", "קתני", "אמר", "להן", "ר'", "מאיר", "וכי", "מי", "טהרו", "לאבר", "זה", "מידי", "נבלה", "שחיטת", "אמו", "אם", "כן", "תתירנו", "באכילה", "אמרו", "לו", "טרפה", "תוכיח", "ששחיטתה", "מטהרתה", "מידי", "נבלה", "ואינה", "מתירתה", "באכילה"]

def named (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-meir» then decide ((words.drop 13).take 2 = ["ר'", "מאיר"]) else
  false
def consequence (pure edible : Bool) := !pure || edible

theorem failure (p e : Bool) :
    named «rava» = true ∧
    named «rabbi-meir» = true ∧
    (words.drop 24).take 4 = ["אם", "כן", "תתירנו", "באכילה"] ∧
    (consequence p e = false ↔ p = true ∧ e = false) := by
  cases p <;> cases e <;> decide

theorem explicitCase :
    named «rava» = true ∧
    named «rabbi-meir» = true ∧
    (words.drop 4).take 3 = ["ואמרי", "לה", "כדי"] ∧
    (words.drop 30).take 2 = ["טרפה", "תוכיח"] ∧
    (words.drop 33).take 6 = ["מטהרתה", "מידי", "נבלה", "ואינה", "מתירתה", "באכילה"] ∧
    (consequence true false = false) := by
  decide

end Talmud.TereifaCounterexample
