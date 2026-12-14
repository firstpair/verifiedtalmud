import VerifiedTalmud.Catalog
/-! 9b:11–12. The flags mark the first consecration and redemption by the one who consecrated. The one who consecrates adds a fifth, not the one who transfers sanctity. -/
namespace Talmud.FifthOnTheSecondConsecration
open Catalog

def paragraph11 : List String := ["א\"ר", "יהושע", "בן", "לוי", "הקדש", "ראשון", "מוסיף", "חומש", "ואין", "הקדש", "שני", "מוסיף", "חומש"]
def paragraph12 : List String := ["אמר", "רב", "פפא", "מאי", "טעמא", "דרבי", "יהושע", "בן", "לוי", "אמר", "קרא", "(ויקרא", "כז,", "טו)", "ואם", "המקדיש", "יגאל", "את", "ביתו", "ויסף", "חמישית", "מקדיש", "ולא", "המתפיס"]

def words : List String := paragraph11 ++ paragraph12
abbrev addsFifth (firstConsecration consecratorRedeems : Bool) : Bool := firstConsecration && consecratorRedeems

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 3).take 1 = ["לוי"]) else
  if p = «rav-pappa» then decide ((words.drop 15).take 1 = ["פפא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 4).take 9 = ["הקדש", "ראשון", "מוסיף", "חומש", "ואין", "הקדש", "שני", "מוסיף", "חומש"]) ∧
    (addsFifth f true = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 32).take 5 = ["ויסף", "חמישית", "מקדיש", "ולא", "המתפיס"]) ∧
    (addsFifth true c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.FifthOnTheSecondConsecration
