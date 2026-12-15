import VerifiedTalmud.Catalog
/-! 3a:22–24. Rav Adda bar Mattana (the catalog spells מתנא) reverses Rabbah’s distinction: in an alleyway it is unfit, in a sukka it is fit. The flag marks a sukka. In an alleyway thinning would leave a beam blown away by the wind; in a sukka it would leave more sun than shade. -/
namespace Talmud.AddaBarMattanaReversesRabbah
open Catalog

def paragraph22 : List String := ["רב", "אדא", "בר", "מתנה", "מתני", "להא", "שמעתא", "דרבה", "איפכא", "אמר", "רבה", "במבוי", "פסול", "בסוכה", "כשירה"]
def paragraph23 : List String := ["מאי", "שנא", "סוכה", "דכשירה", "דאמרינן", "קלוש", "במבוי", "נמי", "לימא", "קלוש"]
def paragraph24 : List String := ["אי", "קלשת", "הוי", "לה", "קורה", "הניטלת", "ברוח", "הכא", "נמי", "אי", "קלשת", "הויא", "לה", "חמתה", "מרובה", "מצילתה", "אלא", "על", "כרחך", "נעשית", "צילתה", "מרובה", "מחמתה", "הכא", "נמי", "ע\"כ", "נעשו", "כשפודין", "של", "מתכת"]

def words : List String := paragraph22 ++ paragraph23 ++ paragraph24
abbrev fitAbove20 (version : Person) (sukka : Bool) : Bool := if version = «rav-adda-b-matna» then sukka else !sukka
abbrev afterThinning (alley : Bool) : String := if alley then "beam blown by wind" else "more sun than shade"

def inPassage (p : Person) : Bool :=
  if p = «rav-adda-b-matna» then decide ((words.drop 0).take 4 = ["רב", "אדא", "בר", "מתנה"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 7).take 1 = ["דרבה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-adda-b-matna» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 9).take 6 = ["אמר", "רבה", "במבוי", "פסול", "בסוכה", "כשירה"]) ∧
    (fitAbove20 «rav-adda-b-matna» s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rav-adda-b-matna» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 25).take 7 = ["אי", "קלשת", "הוי", "לה", "קורה", "הניטלת", "ברוח"]) ∧
    (afterThinning true = "beam blown by wind" ∧ afterThinning false = "more sun than shade") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AddaBarMattanaReversesRabbah
