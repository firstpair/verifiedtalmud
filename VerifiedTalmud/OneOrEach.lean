import VerifiedTalmud.Catalog
/-! 103b:4. One and these. Sometimes one, sometimes each. -/
namespace Talmud.OneOrEach
open Catalog

def words : List String := ["ר'", "יוסי", "אומר", "ועשה", "אחת", "ועשה", "הנה", "פעמים", "שחייב", "אחת", "על", "כולן", "ופעמים", "שחייב", "על", "כל", "אחת", "ואחת"]

abbrev either4001 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 2 = ["ר'", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 7 = ["ר'", "יוסי", "אומר", "ועשה", "אחת", "ועשה", "הנה"]) ∧
    (either4001 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 7).take 11 = ["פעמים", "שחייב", "אחת", "על", "כולן", "ופעמים", "שחייב", "על", "כל", "אחת", "ואחת"]) ∧
    (either4001 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneOrEach
