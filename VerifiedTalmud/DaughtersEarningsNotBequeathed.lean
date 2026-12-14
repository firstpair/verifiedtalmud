import VerifiedTalmud.Catalog
/-! 43a:15–16. The second flag selects the limited reading raised in the objection. Rav Kahana is not linked because several sages bear the name. If the verse excludes only payments for seduction, fines and injuries, as Rabba objects and Rav Ḥanina taught, the earnings are not excluded. -/
namespace Talmud.DaughtersEarningsNotBequeathed
open Catalog

def paragraph15 : List String := ["איתמר", "נמי", "א\"ר", "יהודה", "אמר", "רב", "בת", "הניזונת", "מן", "האחין", "מעשה", "ידיה", "לעצמה", "אמר", "רב", "כהנא", "מ\"ט", "דכתיב", "(ויקרא", "כה,", "מו)", "והתנחלתם", "אותם", "לבניכם", "אחריכם", "אותם", "לבניכם", "ולא", "בנותיכם", "לבניכם", "מגיד", "שאין", "אדם", "מוריש", "זכות", "בתו", "לבנו"]
def paragraph16 : List String := ["מתקיף", "לה", "רבה", "ואימא", "בפיתוי", "הבת", "וקנסות", "וחבלות", "הכתוב", "מדבר", "וכן", "תנא", "רב", "חנינא", "בפתוי", "הבת", "וקנסות", "וחבלות", "הכתוב", "מדבר"]

def words : List String := paragraph15 ++ paragraph16
abbrev passesToSons (earnings limitedReading : Bool) := earnings && limitedReading

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 3 = ["יהודה", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 4).take 3 = ["אמר", "רב", "בת"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 31).take 6 = ["שאין", "אדם", "מוריש", "זכות", "בתו", "לבנו"]) ∧
    (passesToSons e false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e r : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 41).take 6 = ["בפיתוי", "הבת", "וקנסות", "וחבלות", "הכתוב", "מדבר"]) ∧
    (passesToSons e r = true ↔ e = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases r <;> decide

end Talmud.DaughtersEarningsNotBequeathed
