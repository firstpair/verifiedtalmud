import VerifiedTalmud.Catalog
/-! 100a:9. The abbreviation is Meir in the aligned reading. The fourth word introduces a baraita. Only the opening description follows the citation formula here. Do not supply the continuation from the next page. -/
namespace Talmud.TheVineyardOpeningIdentifiesTheSource
open Catalog

def words : List String := ["אלא", "הא", "ר\"מ", "דתניא", "מחיצת", "הכרם", "שנפרצה"]

abbrev attribution := words.take 4
abbrev exampleWords := words.drop 4

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 1 = ["ר\"מ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 4 = ["אלא", "הא", "ר\"מ", "דתניא"]) ∧
    (attribution = ["אלא","הא","ר\"מ","דתניא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 4).take 3 = ["מחיצת", "הכרם", "שנפרצה"]) ∧
    (exampleWords = ["מחיצת","הכרם","שנפרצה"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheVineyardOpeningIdentifiesTheSource
