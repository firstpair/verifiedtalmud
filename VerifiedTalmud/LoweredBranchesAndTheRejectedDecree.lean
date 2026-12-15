import VerifiedTalmud.Catalog
/-! 9b:4–5. Assume sparse tree shade and adequate valid roofing. Mixed means the branches were lowered and incorporated. Compare the proposed extension of invalidity with the conclusion declining it. -/
namespace Talmud.LoweredBranchesAndTheRejectedDecree
open Catalog

def paragraph4 : List String := ["וכי", "חמתו", "מרובה", "מצלתו", "מאי", "הוי", "הא", "קא", "מצטרף", "סכך", "פסול", "בהדי", "סכך", "כשר", "אמר", "רב", "פפא", "בשחבטן"]
def paragraph5 : List String := ["אי", "בשחבטן", "מאי", "למימרא", "מהו", "דתימא", "ניגזור", "היכא", "דחבטן", "אטו", "היכא", "דלא", "חבטן", "קמ\"ל", "דלא", "גזרינן"]

def words : List String := paragraph4 ++ paragraph5
abbrev interpreter := «rav-pappa»
abbrev fit (mixed decree : Bool) := mixed && !decree

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 15).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 6).take 8 = ["הא", "קא", "מצטרף", "סכך", "פסול", "בהדי", "סכך", "כשר"] ∧
     (words.drop 14).take 4 = ["אמר", "רב", "פפא", "בשחבטן"]) ∧
    (interpreter = «rav-pappa» ∧ fit m false = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 24).take 10 = ["ניגזור", "היכא", "דחבטן", "אטו", "היכא", "דלא", "חבטן", "קמ\"ל", "דלא", "גזרינן"]) ∧
    (fit m true ≠ fit m false ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.LoweredBranchesAndTheRejectedDecree
