import VerifiedTalmud.Catalog
/-! 15b:10. Model the later act as permitted. Reading the sequence as a change in permission forces the earlier state to differ. Without a required change both earlier states fit. This isolates the interpretive premise in the inference. -/
namespace Talmud.DavidMourningInference
open Catalog

def words : List String := ["אבל", "אסור", "בתשמיש", "המטה", "דכתיב", "(שמואל", "ב", "יב,", "כד)", "וינחם", "דוד", "את", "בת", "שבע", "אשתו", "ויבא", "אליה", "מכלל", "דמעיקרא", "אסור"]

abbrev consistent (before after changed : Bool) := after = true ∧ (changed = true → before ≠ after)

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 10).take 1 = ["דוד"]) else
  false

theorem textualCase (before : Bool) :
    (inPassage «king-david» = true ∧
     (words.drop 9).take 5 = ["וינחם", "דוד", "את", "בת", "שבע"] ∧
     (words.drop 15).take 2 = ["ויבא", "אליה"] ∧
     (words.drop 17).take 3 = ["מכלל", "דמעיקרא", "אסור"]) ∧
    (consistent before true true ↔ before = false) := by
  refine ⟨by decide, ?_⟩
  cases before <;> decide

theorem consequence (changed : Bool) :
    (inPassage «king-david» = true ∧
     (words.drop 15).take 2 = ["ויבא", "אליה"] ∧
     (words.drop 17).take 3 = ["מכלל", "דמעיקרא", "אסור"]) ∧
    ((consistent true true changed ∧ consistent false true changed) ↔ changed = false) := by
  refine ⟨by decide, ?_⟩
  cases changed <;> decide

end Talmud.DavidMourningInference
