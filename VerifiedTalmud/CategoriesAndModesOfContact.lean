import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 43b:16. If the comparison covers the mode of transmission, contact in the first case forces it in the second. Listing the categories does not by itself impose the premise of parallel modes. Both valuations of contact in the second case then remain possible. -/
namespace Talmud.CategoriesAndModesOfContact
open Catalog

def words : List String := ["והא", "דומיא", "דשרץ", "קתני", "מה", "שרץ", "בנגיעה", "אף", "שכבת", "זרע", "בנגיעה", "אמר", "רב", "אדא", "בר", "אהבה", "שום", "שרץ", "קתני", "ושום", "שכבת", "זרע", "קתני"]

abbrev objection1380 (parallel first second : Bool) := !(parallel && first) || second

def inPassage (p : Person) : Bool :=
  if p = «rav-adda-bar-ahava-unspecified» then decide ((words.drop 12).take 4 = ["רב", "אדא", "בר", "אהבה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-adda-bar-ahava-unspecified» = true ∧
     (words.drop 4).take 7 = ["מה", "שרץ", "בנגיעה", "אף", "שכבת", "זרע", "בנגיעה"]) ∧
    (objection1380 true true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-adda-bar-ahava-unspecified» = true ∧
     (words.drop 16).take 7 = ["שום", "שרץ", "קתני", "ושום", "שכבת", "זרע", "קתני"]) ∧
    (objection1380 false true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.CategoriesAndModesOfContact
