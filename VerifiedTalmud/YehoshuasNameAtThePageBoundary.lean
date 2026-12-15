import VerifiedTalmud.Catalog
/-! 156b:10. Identify Rabbi Yehoshua by the complete two-word introduction. Only the speaker is present here. Leave the teaching to the continuation. -/
namespace Talmud.YehoshuasNameAtThePageBoundary
open Catalog

def words : List String := ["רבי", "יהושע"]

abbrev introduction (name : String) (body : List String) := ["רבי", name] ++ body

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 0).take 2 = ["רבי", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 0).take 2 = ["רבי", "יהושע"]) ∧
    (words.head? = some "רבי" ∧ words.tail = ["יהושע"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (body : List String) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 0).take 2 = ["רבי", "יהושע"]) ∧
    (introduction "יהושע" body = words ↔ body = []) := by
  refine ⟨by decide, ?_⟩
  simp [introduction, words]

end Talmud.YehoshuasNameAtThePageBoundary
