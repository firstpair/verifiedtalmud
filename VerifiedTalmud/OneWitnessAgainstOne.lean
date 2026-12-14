import VerifiedTalmud.Catalog
/-! 31b:14–15. The first flag says the Torah believes the first witness, the second that those denying are two. Where the Torah believes one witness he counts as two, so only two can contradict him. The first flag selects Ulla’s reading, the second says the testimony is contradicted. Ulla, and Rabbi Yitzḥak with him, teach that she does not drink; Rabbi Ḥiyya that she does. Rabbi Yitzḥak is left unnamed because several catalog entries fit. -/
namespace Talmud.OneWitnessAgainstOne
open Catalog

def paragraph14 : List String := ["וכיון", "דמדאורייתא", "עד", "אחד", "מהימן", "אידך", "היכי", "מצי", "מכחיש", "ליה", "והא", "אמר", "עולא", "כל", "מקום", "שהאמינה", "תורה", "עד", "אחד", "הרי", "כאן", "שנים", "ואין", "דבריו", "של", "אחד", "במקום", "שנים"]
def paragraph15 : List String := ["אלא", "אמר", "עולא", "תני", "לא", "היתה", "שותה", "וכן", "אמר", "רבי", "יצחק", "לא", "היתה", "שותה", "ורבי", "חייא", "אמר", "היתה", "שותה"]

def words : List String := paragraph14 ++ paragraph15
abbrev denialCounts (firstBelieved deniersAreTwo : Bool) := !firstBelieved || deniersAreTwo
abbrev drinks (ullaView contradicted : Bool) := !ullaView && contradicted

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 10).take 4 = ["והא", "אמר", "עולא", "כל"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 42).take 4 = ["ורבי", "חייא", "אמר", "היתה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 13).take 9 = ["כל", "מקום", "שהאמינה", "תורה", "עד", "אחד", "הרי", "כאן", "שנים"]) ∧
    (denialCounts true t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (u : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 42).take 5 = ["ורבי", "חייא", "אמר", "היתה", "שותה"]) ∧
    (drinks u true = true ↔ u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.OneWitnessAgainstOne
