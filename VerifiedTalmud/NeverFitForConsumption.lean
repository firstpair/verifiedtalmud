import VerifiedTalmud.Catalog
/-! 18a:5. The question concerns Rava’s enumeration for Rabbi Shimon. Compare reading Rabbi Eliezer’s prohibition from present disqualification alone with requiring fitness at an earlier point. The burnt offering was never edible. Contrast the first rule with the separate rule for an offering wholly burned. The latter is considered on the next side, beyond the verse used in the original count. -/
namespace Talmud.NeverFitForConsumption
open Catalog

def words : List String := ["ולילקי", "נמי", "כדר'", "אליעזר", "דאמר", "ר'", "אליעזר", "(שמות", "כט,", "לג)", "לא", "יאכל", "כי", "קדש", "(הוא)"]
def context18ap3 : List String := ["גופא", "אמר", "רבא", "זר", "שאכל", "מן", "העולה", "לפני", "זריקה", "חוץ", "לחומה", "לרבי", "שמעון", "לוקה", "חמש", "ולילקי", "נמי", "משום", "(שמות", "כט,", "לג)", "וזר", "לא", "יאכל", "כי", "קדש", "הם", "הני", "מילי", "היכא", "דלכהנים", "חזי", "הכא", "דלכהנים", "נמי", "לא", "חזי"]
def context18bp1 : List String := ["כל", "שבקדש", "פסול", "בא", "הכתוב", "ליתן", "לא", "תעשה", "על", "אכילתו", "הני", "מילי", "היכא", "דקודם", "פסולו", "חזי", "הכא", "דקודם", "פסולו", "נמי", "לא", "חזי"]
def context18bp2 : List String := ["ולילקי", "נמי", "כאידך", "דר'", "אליעזר", "דתניא", "רבי", "אליעזר", "אומר", "כל", "שהוא", "בכליל", "תהיה", "ליתן", "לא", "תעשה", "על", "אכילתו", "אין", "הכי", "נמי", "ורבא", "מהאי", "קרא", "קאמר"]


def proposed (sacred presentlyUnfit : Bool) := sacred && presentlyUnfit
def additional (sacred nowUnfit priorFit : Bool) :=
  proposed sacred nowUnfit && priorFit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 4).take 3 = ["דאמר", "ר'", "אליעזר"]) else
  if p = «rava» then decide ((context18ap3.drop 1).take 2 = ["אמר", "רבא"]) else
  if p = «shimon-bar-yochai» then decide ((context18ap3.drop 11).take 2 = ["לרבי", "שמעון"]) else
  false

theorem suggestion (s u f : Bool) :
    (inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context18bp1.drop 10).take 6 = ["הני", "מילי", "היכא", "דקודם", "פסולו", "חזי"] ∧
     (words.drop 0).take 4 = ["ולילקי", "נמי", "כדר'", "אליעזר"] ∧
     (words.drop 10).take 4 = ["לא", "יאכל", "כי", "קדש"]) ∧
    (proposed s u ≠ additional s u f ↔ s = true ∧ u = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases u <;> cases f <;> decide

theorem twoSources (whollyBurned : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context18bp1.drop 10).take 6 = ["הני", "מילי", "היכא", "דקודם", "פסולו", "חזי"] ∧
     (context18bp1.drop 16).take 6 = ["הכא", "דקודם", "פסולו", "נמי", "לא", "חזי"] ∧
     (context18bp2.drop 9).take 9 = ["כל", "שהוא", "בכליל", "תהיה", "ליתן", "לא", "תעשה", "על", "אכילתו"] ∧
     (words.drop 10).take 5 = ["לא", "יאכל", "כי", "קדש", "(הוא)"]) ∧
    ((additional true true false || whollyBurned) ≠ additional true true false ↔ whollyBurned = true) := by
  refine ⟨by decide, ?_⟩
  cases whollyBurned <;> decide

end Talmud.NeverFitForConsumption
