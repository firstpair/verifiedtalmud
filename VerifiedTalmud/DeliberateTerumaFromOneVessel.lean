import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 89a:11–13. The flags mark that two vessels are involved and that he was told to separate again. With two vessels the difference is visible and he will comply; with one vessel he would not. The flags mark that we follow Rav Natan and that the separation was deliberate. For him it does nothing to fix the remainder, but it is teruma. He is the catalog’s Rav Natan bar Oshaya. -/
namespace Talmud.DeliberateTerumaFromOneVessel
open Catalog

def paragraph11 : List String := ["ורמי", "מזיד", "אמזיד", "הכא", "קתני", "במזיד", "לא", "עשה", "כלום", "התם", "תנן", "התורם", "משאין", "נקוב", "על", "נקוב", "תרומה", "ויחזור", "ויתרום"]
def paragraph12 : List String := ["בתרי", "מאני", "ציית", "בחד", "מנא", "לא", "ציית"]
def paragraph13 : List String := ["ולרב", "נתן", "ברבי", "אושעיא", "דאמר", "לא", "עשה", "ולא", "כלום", "לתקן", "שירים", "אבל", "תרומה", "הוי"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev willComply (twoVessels toldToRedo : Bool) : Bool := twoVessels && toldToRedo
abbrev terumaTakes (natanView deliberate : Bool) : Bool := natanView || !deliberate

def inPassage (p : Person) : Bool :=
  if p = «rav-natan-b-oshaya» then decide ((words.drop 26).take 4 = ["ולרב", "נתן", "ברבי", "אושעיא"]) else
  false

theorem textualCase (t r : Bool) :
    (inPassage «rav-natan-b-oshaya» = true ∧
     (words.drop 19).take 7 = ["בתרי", "מאני", "ציית", "בחד", "מנא", "לא", "ציית"]) ∧
    (willComply t r = true ↔ t = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases r <;> decide

theorem consequence (n : Bool) :
    (inPassage «rav-natan-b-oshaya» = true ∧
     (words.drop 35).take 5 = ["לתקן", "שירים", "אבל", "תרומה", "הוי"]) ∧
    (terumaTakes n true = n ∧ terumaTakes n false = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.DeliberateTerumaFromOneVessel
