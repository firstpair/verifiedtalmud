import VerifiedTalmud.Catalog
/-! 18b:1. A false flag denotes the first offspring and a true flag the second. The teaching is brought in support of Rabbi Yehoshua ben Levi. The model compares only the two generations it names. -/
namespace Talmud.FirstOffspringOnly
open Catalog

def words : List String := ["תני", "רבי", "חייא", "לסיועי", "לר'", "יהושע", "בן", "לוי", "(ויקרא", "ג,", "ז)", "אם", "כשב", "הוא", "מקריב", "ולד", "ראשון", "קרב", "ולד", "שני", "אינו", "קרב"]

abbrev offered (second : Bool) := !second

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 2).take 1 = ["חייא"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 5).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 15).take 7 = ["ולד", "ראשון", "קרב", "ולד", "שני", "אינו", "קרב"]) ∧
    (offered s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 0).take 4 = ["תני", "רבי", "חייא", "לסיועי"]) ∧
    (offered a = offered b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.FirstOffspringOnly
