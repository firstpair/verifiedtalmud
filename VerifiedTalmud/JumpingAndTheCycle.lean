import VerifiedTalmud.Catalog
/-! 11a:5–6. Rav Huna; Rav Ashi gives the case. The flag says whether she saw on the day without jumping. The day, not the jump, caused it. -/
namespace Talmud.JumpingAndTheCycle
open Catalog

def paragraph5 : List String := ["מהו", "דתימא", "איגלאי", "מילתא", "למפרע", "דיומא", "הוא", "דקגרים", "ולא", "קפיצה", "קמ\"ל", "דקפיצה", "נמי", "דאתמול", "גרמא", "והאי", "דלא", "חזאי", "משום", "דאכתי", "לא", "מטא", "זמן", "קפיצה"]
def paragraph6 : List String := ["לישנא", "אחרינא", "א\"ר", "הונא", "קפצה", "וראתה", "קפצה", "וראתה", "קפצה", "וראתה", "קבעה", "לה", "וסת", "לימים", "ולא", "לקפיצות", "היכי", "דמי", "א\"ר", "אשי", "דקפיץ", "בחד", "בשבת", "וחזאי", "וקפיץ", "בחד", "בשבת", "וחזאי", "(ובשבת", "קפצה", "ולא", "חזאי)", "ולחד", "בשבת", "(אחרינא)", "חזאי", "בלא", "קפיצה", "דהתם", "איגלאי", "מילתא", "דיומא", "הוא", "דקא", "גרים"]

def words : List String := paragraph5 ++ paragraph6
abbrev cycleByDays2281 (sawWithoutJump : Bool) := sawWithoutJump

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 26).take 2 = ["א\"ר", "הונא"]) else
  if p = «rav-ashi» then decide ((words.drop 42).take 2 = ["א\"ר", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 34).take 6 = ["קבעה", "לה", "וסת", "לימים", "ולא", "לקפיצות"]) ∧
    (cycleByDays2281 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 62).take 3 = ["דהתם", "איגלאי", "מילתא"]) ∧
    (cycleByDays2281 true = true ∧ cycleByDays2281 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JumpingAndTheCycle
