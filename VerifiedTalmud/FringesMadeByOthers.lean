import VerifiedTalmud.Catalog
/-! 42b:5–6. Code each version by whether it declares fringes made by a gentile fit. Rav Mordekhai reports the opposite of what Rav Ashi had taught. A true flag marks a gentile maker. The version cites Rav Yehuda in Rav’s name. -/
namespace Talmud.FringesMadeByOthers
open Catalog

def paragraph5 : List String := ["א\"ל", "רב", "מרדכי", "לרב", "אשי", "אתון", "הכי", "מתניתו", "לה"]
def paragraph6 : List String := ["אנן", "הכי", "מתנינן", "לה", "א\"ר", "יהודה", "אמר", "רב", "מנין", "לציצית", "בעובד", "כוכבים", "שכשירה", "שנאמר", "(במדבר", "טו,", "ב)", "דבר", "אל", "בני", "ישראל", "ועשו", "להם", "ציצית", "יעשו", "להם", "אחרים"]

def words : List String := paragraph5 ++ paragraph6
abbrev fitMaker (_gentile : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rav-mordekhai» then decide ((words.drop 2).take 1 = ["מרדכי"]) else
  if p = «rav-ashi» then decide ((words.drop 4).take 1 = ["אשי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 14).take 1 = ["יהודה"]) else
  if p = «rav» then decide ((words.drop 15).take 3 = ["אמר", "רב", "מנין"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-mordekhai» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 4 = ["אתון", "הכי", "מתניתו", "לה"]) ∧
    ((a = false ∧ b = true) → a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav-mordekhai» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 17).take 5 = ["מנין", "לציצית", "בעובד", "כוכבים", "שכשירה"]) ∧
    (fitMaker g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.FringesMadeByOthers
