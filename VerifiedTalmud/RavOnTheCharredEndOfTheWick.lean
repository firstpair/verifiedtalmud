import VerifiedTalmud.Catalog
/-! 22a:7. Use the aligned gloss of the Aramaic term. Coverage records only whether an example matches this ruling. The description combines a charred end with an improving purpose. Cases outside the description receive no ruling here. -/
namespace Talmud.RavOnTheCharredEndOfTheWick
open Catalog

def words : List String := ["אמר", "רב", "קנבא", "שרי:"]

abbrev teacher := «rav»
abbrev covered (charred improving : Bool) := charred && improving

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 1 = ["רב"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 4 = ["אמר", "רב", "קנבא", "שרי:"]) ∧
    (teacher = «rav» ∧ covered c true = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 2).take 2 = ["קנבא", "שרי:"]) ∧
    (covered false p = false ∧ covered true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.RavOnTheCharredEndOfTheWick
