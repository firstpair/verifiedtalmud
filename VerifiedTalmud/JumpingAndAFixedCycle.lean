import VerifiedTalmud.Catalog
/-! 11a:2–4. Rav Huna says three: jumped and saw, three times over. The first flag marks the days, the second the jumps. Not days alone nor jumps alone, but both together; Rav Ashi gives the case. -/
namespace Talmud.JumpingAndAFixedCycle
open Catalog

def paragraph2 : List String := ["ואם", "ראתה", "ראשונה", "וכו'", "א\"ר", "הונא", "קפצה", "וראתה", "קפצה", "וראתה", "קפצה", "וראתה", "קבעה", "לה", "וסת", "למאי", "אילימא", "לימים", "הא", "כל", "יומא", "דלא", "קפיץ", "לא", "חזאי"]
def paragraph3 : List String := ["אלא", "לקפיצות", "והתניא", "כל", "שתקבענה", "מחמת", "אונס", "אפילו", "כמה", "פעמים", "לא", "קבעה", "וסת", "מאי", "לאו", "לא", "קבעה", "וסת", "כלל"]
def paragraph4 : List String := ["לא", "לא", "קבעה", "וסת", "לימים", "לחודייהו", "ולקפיצות", "לחודייהו", "אבל", "קבעה", "לה", "וסת", "לימים", "ולקפיצות", "לימים", "לחודייהו", "פשיטא", "אמר", "רב", "אשי", "כגון", "דקפיץ", "בחד", "בשבת", "וחזאי", "וקפיץ", "בחד", "בשבת", "וחזאי", "[ובשבת", "קפצה", "ולא", "חזאי]", "ולחד", "בשבת", "חזאי", "בלא", "קפיצה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev fixedCycle (times : Nat) : Bool := decide (times ≥ 3)
abbrev combinedCycle (days jumps : Bool) : Bool := days && jumps

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 5).take 2 = ["הונא", "קפצה"]) else
  if p = «rav-ashi» then decide ((words.drop 61).take 4 = ["אמר", "רב", "אשי", "כגון"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 6).take 9 = ["קפצה", "וראתה", "קפצה", "וראתה", "קפצה", "וראתה", "קבעה", "לה", "וסת"]) ∧
    (fixedCycle 3 = true ∧ fixedCycle 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (j : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 53).take 5 = ["קבעה", "לה", "וסת", "לימים", "ולקפיצות"]) ∧
    (combinedCycle true j = j) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.JumpingAndAFixedCycle
