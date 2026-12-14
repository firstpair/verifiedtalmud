import VerifiedTalmud.Catalog
/-! 39a:10–11. A true flag follows Rabbi Meir, who treats them as already harvested. This is the practical difference proposed by Rabbi Yose son of Rabbi Ḥanina. A true flag marks produce that deteriorates while it stands. The reply contrasts it with what improves. -/
namespace Talmud.GrapesReadyForHarvest
open Catalog

def paragraph10 : List String := ["וא\"ר", "יוסי", "בר'", "חנינא", "ענבים", "העומדות", "ליבצר", "איכא", "בינייהו", "דרבי", "מאיר", "סבר", "כבצורות", "דמיין", "ורבנן", "סברי", "לאו", "כבצורות", "דמיין"]
def paragraph11 : List String := ["אפי'", "תימא", "רבי", "מאיר", "עד", "כאן", "לא", "קאמר", "ר\"מ", "התם", "אלא", "בענבים", "דכמה", "דקיימין", "מיכחש", "כחישי", "אבל", "הכא", "כמה", "דקאי", "אשבוחי", "משבח"]

def words : List String := paragraph10 ++ paragraph11
abbrev likeHarvested (meirView : Bool) := meirView
abbrev meirApplies (deteriorates : Bool) := deteriorates

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 1).take 3 = ["יוסי", "בר'", "חנינא"]) else
  if p = «rabbi-meir» then decide ((words.drop 9).take 2 = ["דרבי", "מאיר"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 11).take 8 = ["סבר", "כבצורות", "דמיין", "ורבנן", "סברי", "לאו", "כבצורות", "דמיין"]) ∧
    (likeHarvested a ≠ likeHarvested b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 33).take 2 = ["מיכחש", "כחישי"] ∧
     (words.drop 39).take 2 = ["אשבוחי", "משבח"]) ∧
    (meirApplies d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.GrapesReadyForHarvest
