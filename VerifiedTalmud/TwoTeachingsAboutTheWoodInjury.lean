import VerifiedTalmud.Catalog
/-! 13a:7. One hundred dinars is the Mishnah’s figure for her claim, as Rabbi Elazar explains the dispute. Rabbi Elazar is taken as ben Pedat, the colleague of Rabbi Yoḥanan in this discussion. The Gemara grants that on Rabbi Elazar’s reading both teachings are needed; the second exclusion is stated in the next paragraph. -/
namespace Talmud.TwoTeachingsAboutTheWoodInjury
open Catalog

def words : List String := ["בשלמא", "לר'", "אלעזר", "היינו", "דקתני", "תרתי", "חדא", "לאפוקי", "מדרמי", "בר", "חמא"]

abbrev ketubah (ramiView husbandKnew : Bool) : Nat := if ramiView && !husbandKnew then 0 else 100
abbrev teachingsNeeded (excludesRami excludesAnother : Bool) : Nat := (if excludesRami then 1 else 0) + (if excludesAnother then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 3 = ["אלעזר", "היינו", "דקתני"]) else
  if p = «rami-b-hama» then decide ((words.drop 8).take 3 = ["מדרמי", "בר", "חמא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 6).take 5 = ["חדא", "לאפוקי", "מדרמי", "בר", "חמא"]) ∧
    (ketubah true false = 0 ∧ ketubah false false = 100) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 3).take 3 = ["היינו", "דקתני", "תרתי"]) ∧
    (teachingsNeeded true true = 2 ∧ teachingsNeeded true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoTeachingsAboutTheWoodInjury
