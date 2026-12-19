import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 4b:6. The flag says whose view; valid. Invalid. -/
namespace Talmud.FourPostsRoofed
open Catalog

def words : List String := ["ת\"ר", "נעץ", "ארבעה", "קונדיסין", "וסיכך", "על", "גבן", "ר'", "יעקב", "מכשיר", "וחכמים", "פוסלין"]

abbrev valid4070 (yaakov : Bool) : Bool := yaakov

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-sukkah-posts» then decide ((words.drop 7).take 2 = ["ר'", "יעקב"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yaakov-sukkah-posts» = true ∧
     (words.drop 1).take 9 = ["נעץ", "ארבעה", "קונדיסין", "וסיכך", "על", "גבן", "ר'", "יעקב", "מכשיר"]) ∧
    (valid4070 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yaakov-sukkah-posts» = true ∧
     (words.drop 10).take 2 = ["וחכמים", "פוסלין"]) ∧
    (valid4070 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourPostsRoofed
