import VerifiedTalmud.Catalog
/-! 52b:17. Rabbi Yohanan speaks here. Lead-in attributing the next ruling to Rabbi Yohanan. -/
namespace Talmud.YohananStatementLead
open Catalog

def words : List String := ["אמר", "ר'", "יוחנן"]

abbrev attributedToYohanan4446 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["ר'", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 3 = ["אמר", "ר'", "יוחנן"]) ∧
    (attributedToYohanan4446 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 3 = ["אמר", "ר'", "יוחנן"]) ∧
    (attributedToYohanan4446 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YohananStatementLead
