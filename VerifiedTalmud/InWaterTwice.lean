import VerifiedTalmud.Catalog
/-! 5a:3. Water. Amplify and restrict. -/
namespace Talmud.InWaterTwice
open Catalog

def words : List String := ["דתנא", "דבי", "ר'", "ישמעאל", "(ויקרא", "יא,", "לב)", "במים", "במים", "שני", "פעמים", "אין", "זה", "כלל", "ופרט", "אלא", "ריבה", "ומיעט"]

abbrev amplify5116 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 2).take 2 = ["ר'", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 7).take 4 = ["במים", "במים", "שני", "פעמים"]) ∧
    (amplify5116 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 15).take 3 = ["אלא", "ריבה", "ומיעט"]) ∧
    (amplify5116 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InWaterTwice
