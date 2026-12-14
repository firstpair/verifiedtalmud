import VerifiedTalmud.Catalog
/-! 24b:9–10. The first flag marks that witnesses were present, as Rav requires. The second marks the ruling that a man who married her need not divorce. Rav Sheshet says Rav must have been dozing when he said it. -/
namespace Talmud.SuspectedAndThenMarried
open Catalog

def paragraph9 : List String := ["הנטען", "על", "אשת", "איש", "וכו':", "אמר", "רב", "ובעדים"]
def paragraph10 : List String := ["אמר", "רב", "ששת", "אמינא", "כי", "ניים", "ושכיב", "רב", "אמר", "להאי", "שמעתתא", "דתניא", "הנטען", "על", "אשת", "איש", "והוציאוה", "על", "ידו", "ונתגרשה", "מתחת", "ידי", "אחר", "אם", "כנס", "לא", "יוציא"]

def words : List String := paragraph9 ++ paragraph10
abbrev difficulty (witnesses mayStay : Bool) := witnesses && mayStay

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 5).take 2 = ["אמר", "רב"]) else
  if p = «rav-sheshet» then decide ((words.drop 9).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase (w s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 7).take 1 = ["ובעדים"]) ∧
    (difficulty w s = true ↔ w = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 31).take 4 = ["אם", "כנס", "לא", "יוציא"]) ∧
    (difficulty w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.SuspectedAndThenMarried
