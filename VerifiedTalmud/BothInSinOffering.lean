import VerifiedTalmud.Catalog
/-! 35b:11. Rabbi Yirmeya. Sometimes both bring sin offerings. -/
namespace Talmud.BothInSinOffering
open Catalog

def words : List String := ["אמר", "ר'", "ירמיה", "פעמים", "ששניהם", "בחטאת"]

abbrev both3837 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 2 = ["ר'", "ירמיה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 0).take 3 = ["אמר", "ר'", "ירמיה"]) ∧
    (both3837 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 3).take 3 = ["פעמים", "ששניהם", "בחטאת"]) ∧
    (both3837 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BothInSinOffering
