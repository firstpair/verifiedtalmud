import VerifiedTalmud.Catalog
/-! 25b:16. Hallel is said only with a satisfied soul and a full stomach; the flags mark that rain fell and that the people had eaten. Abaye and Rava both say it; anyone the model marks as giving the reason is one of the two. -/
namespace Talmud.HallelAfterEatingInLod
open Catalog

def words : List String := ["מעשה", "וגזרו", "תענית", "בלוד", "כו':", "ונימא", "הלל", "מעיקרא", "אביי", "ורבא", "דאמרי", "תרווייהו", "לפי", "שאין", "אומרים", "הלל"]

abbrev reciteNow (rainFell satisfied : Bool) : Bool := rainFell && satisfied
abbrev explains (p : Person) : Bool := decide (p = «abaye») || decide (p = «rava»)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 8).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 9).take 1 = ["ורבא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 3 = ["ונימא", "הלל", "מעיקרא"]) ∧
    (reciteNow r false = false ∧ reciteNow true true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 8).take 4 = ["אביי", "ורבא", "דאמרי", "תרווייהו"]) ∧
    (∀ p : Person, explains p = true → p = «abaye» ∨ p = «rava») := by
  refine ⟨by decide, ?_⟩
  intro p h
  simp [explains] at h
  exact h

end Talmud.HallelAfterEatingInLod
