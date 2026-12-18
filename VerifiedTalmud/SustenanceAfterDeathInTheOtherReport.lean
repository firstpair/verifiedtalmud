import VerifiedTalmud.Catalog
/-! 85a:14. In this version of Rabbi Elazar’s question to Rabbi Yohanan at 85a:11, isolate the objection while he lives. Assume all other requirements for support. Hold the duty to separate fixed as a feature of the prior marriage. Compare the during-life demand with the claim against the estate. -/
namespace Talmud.SustenanceAfterDeathInTheOtherReport
open Catalog

def words : List String := ["אית", "דאמר", "אמר", "ליה", "תניא", "יש", "לה", "הא", "בעמוד", "והוצא", "קאי", "ואלא", "התניא", "יש", "לה", "כי", "תניא", "ההיא", "לאחר", "מיתה"]

def context85ap11 : List String := ["בעא", "מיניה", "רבי", "אלעזר", "מרבי", "יוחנן", "אלמנה", "לכ\"ג", "גרושה", "וחלוצה", "לכהן", "הדיוט", "יש", "להן", "מזונות", "או", "אין", "להן", "מזונות", "היכי", "דמי", "אילימא", "דיתבה", "תותיה", "בעמוד", "והוצא", "קאי", "מזונות", "אית", "לה", "לא", "צריכא", "שהלך", "הוא", "למדינת", "הים", "ולותה", "ואכלה", "מאי"]
abbrev support2097 (alive mustSeparate : Bool) := !alive || !mustSeparate
def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((context85ap11.drop 2).take 2 = ["רבי", "אלעזר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context85ap11.drop 4).take 2 = ["מרבי", "יוחנן"]) else
  false

theorem textualCase (a s : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 11 = ["אית", "דאמר", "אמר", "ליה", "תניא", "יש", "לה", "הא", "בעמוד", "והוצא", "קאי"] ∧
     (words.drop 15).take 5 = ["כי", "תניא", "ההיא", "לאחר", "מיתה"]) ∧
    (support2097 a s = false ↔ a = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 9 = ["ואלא", "התניא", "יש", "לה", "כי", "תניא", "ההיא", "לאחר", "מיתה"]) ∧
    (support2097 true s ≠ support2097 false s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SustenanceAfterDeathInTheOtherReport
