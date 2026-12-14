import VerifiedTalmud.Catalog
/-! 54b:7–8. The verse sets the fifth beside the money of valuation, which takes a fifth. Rava explains: the one who consecrated, not one who extended sanctity to another item. -/
namespace Talmud.FifthOnTheFifth
open Catalog

def paragraph7 : List String := ["מאי", "הוי", "עלה", "אמר", "רב", "טביומי", "משמיה", "דאביי", "אמר", "קרא", "(ויקרא", "כז,", "טו)", "ויסף", "חמישית", "כסף", "ערכך", "מקיש", "חומשו", "לכסף", "ערכו", "מה", "כסף", "ערכו", "מוסיף", "חומש", "אף", "כסף", "חומשו", "נמי", "מוסיף", "חומש"]
def paragraph8 : List String := ["גופא", "א\"ר", "יהושע", "בן", "לוי", "על", "הקדש", "ראשון", "מוסיף", "חומש", "ועל", "הקדש", "שני", "אין", "מוסיף", "חומש", "אמר", "רבא", "מ\"ט", "דרבי", "יהושע", "בן", "לוי", "אמר", "קרא", "(ויקרא", "כז,", "טו)", "ואם", "המקדיש", "יגאל", "את", "ביתו", "המקדיש", "ולא", "המתפיס"]

def words : List String := paragraph7 ++ paragraph8
abbrev fifthOnFifth (juxtaposed valueAddsFifth : Bool) := juxtaposed && valueAddsFifth
abbrev addsFifth (firstConsecration consecratorRedeems : Bool) := firstConsecration && consecratorRedeems

def inPassage (p : Person) : Bool :=
  if p = «rebbi-tavyome» then decide ((words.drop 3).take 5 = ["אמר", "רב", "טביומי", "משמיה", "דאביי"]) else
  if p = «abaye» then decide ((words.drop 6).take 4 = ["משמיה", "דאביי", "אמר", "קרא"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 34).take 5 = ["יהושע", "בן", "לוי", "על", "הקדש"]) else
  if p = «rava» then decide ((words.drop 46).take 4 = ["מוסיף", "חומש", "אמר", "רבא"]) else
  false

theorem textualCase (j v : Bool) :
    (inPassage «rebbi-tavyome» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 21).take 11 = ["מה", "כסף", "ערכו", "מוסיף", "חומש", "אף", "כסף", "חומשו", "נמי", "מוסיף", "חומש"]) ∧
    (fifthOnFifth j v = true ↔ j = true ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases v <;> decide

theorem consequence (f c : Bool) :
    (inPassage «rebbi-tavyome» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 37).take 11 = ["על", "הקדש", "ראשון", "מוסיף", "חומש", "ועל", "הקדש", "שני", "אין", "מוסיף", "חומש"]) ∧
    (addsFifth f c = true ↔ f = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases c <;> decide

end Talmud.FifthOnTheFifth
