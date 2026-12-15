import VerifiedTalmud.Catalog
/-! 128b:15. Flesh is treated as replaceable and so fails his analogy with death even if detached. The decisive feature among separated parts is the absence of replacement. The predicate tests this criterion alone. -/
namespace Talmud.YoseiHaGeliliOnReplaceableFlesh
open Catalog

def words : List String := ["תניא", "נמי", "גבי", "שרצים", "כהאי", "גוונא", "יכול", "בשר", "הפורש", "מן", "השרצים", "יהא", "טמא", "ת\"ל", "(ויקרא", "יא,", "לב)", "במותם", "מה", "מיתה", "שאינה", "עושה", "חליפין", "אף", "כל", "שאינה", "עושה", "חליפין", "דברי", "רבי", "יוסי", "הגלילי"]

abbrev meetsDeathAnalogy (separated replaceable : Bool) := separated && !replaceable

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 29).take 3 = ["רבי", "יוסי", "הגלילי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 6).take 7 = ["יכול", "בשר", "הפורש", "מן", "השרצים", "יהא", "טמא"]) ∧
    (meetsDeathAnalogy s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 17).take 11 = ["במותם", "מה", "מיתה", "שאינה", "עושה", "חליפין", "אף", "כל", "שאינה", "עושה", "חליפין"]) ∧
    (meetsDeathAnalogy true r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.YoseiHaGeliliOnReplaceableFlesh
