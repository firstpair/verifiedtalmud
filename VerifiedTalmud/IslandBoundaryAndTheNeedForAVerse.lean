import VerifiedTalmud.Catalog
/-! 8a:6–7. Use a local coordinate increasing outwards from the coast. Exclude points exactly on the line. The Sages assign the phrase to the islands. Yehuda treats their inclusion as evident. -/
namespace Talmud.IslandBoundaryAndTheNeedForAVerse
open Catalog

def paragraph6 : List String := ["והנסין", "שבצדדין", "רואין", "אותן", "כאילו", "חוט", "מתוח", "עליהן", "מקפלוריא", "ועד", "ים", "אוקיינוס", "ומנחל", "מצרים", "ועד", "ים", "אוקיינוס", "מן", "החוט", "ולפנים", "א\"י", "מן", "החוט", "ולחוץ", "חו\"ל"]
def paragraph7 : List String := ["ורבנן", "האי", "וגבול", "מאי", "עבדי", "ליה", "מיבעי", "ליה", "לנסין", "ורבי", "יהודה", "נסין", "לא", "צריכי", "קרא:"]

def words : List String := paragraph6 ++ paragraph7
abbrev inside (boundary position : Nat) := position < boundary
abbrev needsVerse (yehuda selfEvident : Bool) := !yehuda && !selfEvident

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 34).take 2 = ["ורבי", "יהודה"]) else
  false

theorem textualCase (p b q : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 8 = ["והנסין", "שבצדדין", "רואין", "אותן", "כאילו", "חוט", "מתוח", "עליהן"] ∧
     (words.drop 17).take 8 = ["מן", "החוט", "ולפנים", "א\"י", "מן", "החוט", "ולחוץ", "חו\"ל"]) ∧
    (p < b → b < q → inside b p ∧ ¬ inside b q) := by
  refine ⟨by decide, ?_⟩
  unfold inside; omega

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 25).take 15 = ["ורבנן", "האי", "וגבול", "מאי", "עבדי", "ליה", "מיבעי", "ליה", "לנסין", "ורבי", "יהודה", "נסין", "לא", "צריכי", "קרא:"]) ∧
    (needsVerse false false = true ∧ needsVerse true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IslandBoundaryAndTheNeedForAVerse
