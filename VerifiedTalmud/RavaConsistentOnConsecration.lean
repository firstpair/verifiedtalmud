import VerifiedTalmud.Catalog
/-! 66b:10. The first flag marks property consecrated, the second leaven on Passover. Rava follows his own principle that these remove property from a lien. The flags are as above. The paragraph lists consecration and leaven; either removes the lien, and property that is neither stays under it. The English continues the list with the freeing of a slave, which begins the next Hebrew segment. -/
namespace Talmud.RavaConsistentOnConsecration
open Catalog

def words : List String := ["רבא", "לטעמיה", "דאמר", "רבא", "הקדש", "חמץ"]

abbrev releasesLien (consecrated leaven : Bool) := consecrated || leaven

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["רבא", "לטעמיה", "דאמר"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["רבא", "לטעמיה", "דאמר", "רבא"]) ∧
    (releasesLien true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 4).take 2 = ["הקדש", "חמץ"]) ∧
    (releasesLien c true = true ∧ releasesLien false false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.RavaConsistentOnConsecration
