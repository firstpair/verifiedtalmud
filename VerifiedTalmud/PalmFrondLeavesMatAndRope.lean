import VerifiedTalmud.Catalog
/-! 96a:10. The first flag says the object now has a new name, the second that the change can be undone. Frond became leaves, so Rava says he acquires it. The rope can be undone and becomes a mat again, so the change does not acquire. -/
namespace Talmud.PalmFrondLeavesMatAndRope
open Catalog

def words : List String := ["אמר", "רבא", "האי", "מאן", "דגזל", "לוליבא", "ועבדינהו", "הוצי", "קני", "דמעיקרא", "לוליבא", "מיקרי", "והשתא", "הוצי", "הוצי", "ועבדינהו", "חופיא", "קני", "מעיקרא", "הוצי", "והשתא", "חופיא", "חופיא", "ועבדיה", "שרשורא", "לא", "קני", "מאי", "טעמא", "דהדר", "סתר", "ליה", "והוי", "חופיא"]

abbrev acquiresByChange (newName reversible : Bool) : Bool := newName && !reversible

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 7 = ["האי", "מאן", "דגזל", "לוליבא", "ועבדינהו", "הוצי", "קני"]) ∧
    (acquiresByChange n false = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 22).take 12 = ["חופיא", "ועבדיה", "שרשורא", "לא", "קני", "מאי", "טעמא", "דהדר", "סתר", "ליה", "והוי", "חופיא"]) ∧
    (acquiresByChange n true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.PalmFrondLeavesMatAndRope
