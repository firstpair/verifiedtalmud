import VerifiedTalmud.Catalog
/-! 27a:19. The flags separate giving treatment from merely stating which drug is good or bad. The exception is worded for speech alone. The model does not extend it to treatment. -/
namespace Talmud.DrugAdviceException
open Catalog

def words : List String := ["אמר", "רב", "חסדא", "אמר", "מר", "עוקבא", "אבל", "אם", "אמר", "לו", "סם", "פלוני", "יפה", "לו", "סם", "פלוני", "רע", "לו", "מותר"]

abbrev permitted (treats advises : Bool) := advises && !treats

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 2).take 1 = ["חסדא"]) else
  if p = «mar-ukva» then decide ((words.drop 5).take 1 = ["עוקבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «mar-ukva» = true ∧
     (words.drop 10).take 9 = ["סם", "פלוני", "יפה", "לו", "סם", "פלוני", "רע", "לו", "מותר"]) ∧
    (permitted false a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «mar-ukva» = true ∧
     (words.drop 6).take 4 = ["אבל", "אם", "אמר", "לו"]) ∧
    (permitted true a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.DrugAdviceException
