import VerifiedTalmud.Catalog
/-! 7a:17. The introductory formula presents the following baraita as support for the preceding ruling. The quotation itself begins on the next page. The final token attaches the linking dalet to Rava’s name. It is the referent of the support formula rather than an attribution of the baraita’s authorship. -/
namespace Talmud.TheBaraitaIntroducedInSupportOfRava
open Catalog

def words : List String := ["תניא", "כוותיה", "דרבא"]

abbrev support120 := words.take 2

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["דרבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 3 = ["תניא", "כוותיה", "דרבא"]) ∧
    (support120 = ["תניא","כוותיה"] ∧ words.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 1).take 2 = ["כוותיה", "דרבא"]) ∧
    (words[2]!.toList = ['ד'] ++ "רבא".toList) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheBaraitaIntroducedInSupportOfRava
