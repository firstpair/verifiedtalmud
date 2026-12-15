import VerifiedTalmud.Catalog
/-! 118a:12. Assume the animal is back in the flock. Isolate Rav’s requirement of knowledge of the return. Apply the mishna’s count clause to the branch in which the owners did not know of the theft. -/
namespace Talmud.RavOnCountingTheReturnedLamb
open Catalog

def words : List String := ["גמ׳", "אמר", "רב", "לדעת", "צריך", "דעת", "שלא", "לדעת", "מנין", "פוטר", "וכי", "קתני", "ומנו", "את", "הצאן", "והיא", "שלימה", "אסיפא"]

abbrev released (knew notified counted : Bool) := if knew then notified else counted

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 1 = ["רב"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 1).take 5 = ["אמר", "רב", "לדעת", "צריך", "דעת"]) ∧
    (released true false c = false ∧ released true true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (k : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 6).take 4 = ["שלא", "לדעת", "מנין", "פוטר"] ∧
     (words.drop 12).take 6 = ["ומנו", "את", "הצאן", "והיא", "שלימה", "אסיפא"]) ∧
    (released k false true = true ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.RavOnCountingTheReturnedLamb
