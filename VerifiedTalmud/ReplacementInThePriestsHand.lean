import VerifiedTalmud.Catalog
/-! 18a:13–14. The flag says the replacement animal is in the priest’s possession. Rabbi Yosei exempts only then, treating the priest as if he had acquired it. The first flag says the replacement is with the priest, the second the concern that the owner would shear and work the animal. On that alternative reason he would be exempt even without the replacement; Rabbi Elazar’s statement rules it out. -/
namespace Talmud.ReplacementInThePriestsHand
open Catalog

def paragraph13 : List String := ["הכל", "מודים", "מאן", "ר'", "יוסי", "פשיטא", "עד", "כאן", "לא", "קא", "פטר", "ר'", "יוסי", "התם", "אלא", "דחליפין", "ביד", "כהן", "דעשו", "שאינו", "זוכה", "כזוכה", "אבל", "אין", "חליפין", "ביד", "כהן", "לא"]
def paragraph14 : List String := ["מהו", "דתימא", "טעמא", "דרבי", "יוסי", "דקסבר", "דאי", "מחייבת", "ליה", "במתנות", "אתי", "ליה", "לידי", "גיזה", "ועבודה", "אע\"ג", "דאין", "חליפין", "ביד", "כהן", "קא", "משמע", "לן"]

def words : List String := paragraph13 ++ paragraph14
abbrev exempt (sage : Person) (replacementWithPriest : Bool) : Bool := decide (sage = «rabbi-yose-b-chalafta») && replacementWithPriest
abbrev exemptAlt (replacementWithPriest shearingConcern : Bool) : Bool := replacementWithPriest || shearingConcern

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 31).take 2 = ["דרבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 14).take 4 = ["אלא", "דחליפין", "ביד", "כהן"]) ∧
    (exempt «rabbi-yose-b-chalafta» true = true ∧ exempt «rabbi-yose-b-chalafta» false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 38).take 5 = ["אתי", "ליה", "לידי", "גיזה", "ועבודה"]) ∧
    (exemptAlt false true = true ∧ exemptAlt r false = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ReplacementInThePriestsHand
