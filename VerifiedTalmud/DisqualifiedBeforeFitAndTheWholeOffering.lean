import VerifiedTalmud.Catalog
/-! 18b:1–2. First flag: the item was fit before it was disqualified; second: it belongs to what must be burned entirely. The general prohibition covers only what was fit before. Rabbi Eliezer (ben Hyrcanus, in a baraita) derives a prohibition for anything subject to “it shall be burned entirely”, whether or not it was fit before; Rava expounded a different verse. -/
namespace Talmud.DisqualifiedBeforeFitAndTheWholeOffering
open Catalog

def paragraph1 : List String := ["כל", "שבקדש", "פסול", "בא", "הכתוב", "ליתן", "לא", "תעשה", "על", "אכילתו", "הני", "מילי", "היכא", "דקודם", "פסולו", "חזי", "הכא", "דקודם", "פסולו", "נמי", "לא", "חזי"]
def paragraph2 : List String := ["ולילקי", "נמי", "כאידך", "דר'", "אליעזר", "דתניא", "רבי", "אליעזר", "אומר", "כל", "שהוא", "בכליל", "תהיה", "ליתן", "לא", "תעשה", "על", "אכילתו", "אין", "הכי", "נמי", "ורבא", "מהאי", "קרא", "קאמר"]

def words : List String := paragraph1 ++ paragraph2
abbrev prohibited (fitBefore wholeOffering : Bool) : Bool := fitBefore || wholeOffering

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 28).take 2 = ["רבי", "אליעזר"]) else
  if p = «rava» then decide ((words.drop 43).take 1 = ["ורבא"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rava» = true ∧
     (words.drop 10).take 6 = ["הני", "מילי", "היכא", "דקודם", "פסולו", "חזי"]) ∧
    (prohibited true k = true ∧ prohibited false false = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rava» = true ∧
     (words.drop 31).take 9 = ["כל", "שהוא", "בכליל", "תהיה", "ליתן", "לא", "תעשה", "על", "אכילתו"]) ∧
    (prohibited f true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.DisqualifiedBeforeFitAndTheWholeOffering
