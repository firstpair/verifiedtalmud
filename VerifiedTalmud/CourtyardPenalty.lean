import VerifiedTalmud.Catalog
/-! 68b:10. The two positions cited in Rav Sheshet’s report for someone who carried out after relinquishing rights. -/
namespace Talmud.CourtyardPenalty
open Catalog

def words : List String := ["אמר", "רב", "אחא", "בר", "חנא", "אמר", "רב", "ששת", "כתנאי", "מי", "שנתן", "רשותו", "והוציא", "בין", "בשוגג", "בין", "במזיד", "אוסר", "דברי", "ר\"מ", "רבי", "יהודה", "אומר", "במזיד", "אוסר", "בשוגג", "אינו", "אוסר"]

def named (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 6).take 2 = ["רב", "ששת"]) else
  if p = «rabbi-meir» then decide ((words.drop 19).take 1 = ["ר\"מ"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 20).take 2 = ["רבי", "יהודה"]) else
  false
def restricts (p : Person) (intentional : Bool) := p = «rabbi-meir» || (p = «rabbi-yehudah-b-ilai» && intentional)

theorem split (i : Bool) :
    named «rav-sheshet» = true ∧
    named «rabbi-meir» = true ∧
    named «rabbi-yehudah-b-ilai» = true ∧
    (words.drop 13).take 5 = ["בין", "בשוגג", "בין", "במזיד", "אוסר"] ∧
    (words.drop 23).take 5 = ["במזיד", "אוסר", "בשוגג", "אינו", "אוסר"] ∧
    (restricts «rabbi-meir» i ≠ restricts «rabbi-yehudah-b-ilai» i ↔ i = false) := by
  cases i <;> decide

theorem common (i : Bool) :
    named «rav-sheshet» = true ∧
    named «rabbi-meir» = true ∧
    named «rabbi-yehudah-b-ilai» = true ∧
    (words.drop 18).take 2 = ["דברי", "ר\"מ"] ∧
    (words.drop 20).take 5 = ["רבי", "יהודה", "אומר", "במזיד", "אוסר"] ∧
    ((restricts «rabbi-meir» i = true ∧ restricts «rabbi-yehudah-b-ilai» i = true) ↔ i = true) := by
  cases i <;> decide

end Talmud.CourtyardPenalty
