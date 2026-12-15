import VerifiedTalmud.Catalog
/-! 51a:20. The first flag marks wrapping in a cloak, the second spreading a cloth on the head. Rav Pappa wrapped himself and sat. The flags are as above. Rav Asi spread a cloth on his head; either form counts as covering. Rav Asi is not named because the catalog has two entries spelled רב אסי. -/
namespace Talmud.WrappingForGrace
open Catalog

def words : List String := ["עיטוף", "רב", "פפא", "מעטף", "ויתיב", "רב", "אסי", "פריס", "סודרא", "על", "רישיה"]

abbrev covered (wraps cloth : Bool) : Bool := wraps || cloth

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 3 = ["רב", "פפא", "מעטף"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 1).take 4 = ["רב", "פפא", "מעטף", "ויתיב"]) ∧
    (covered true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (x : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 5).take 6 = ["רב", "אסי", "פריס", "סודרא", "על", "רישיה"]) ∧
    (covered false true = true ∧ covered false false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.WrappingForGrace
