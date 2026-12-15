import VerifiedTalmud.Catalog
/-! 19b:16. Assume a thanks offering discharges the vow. Treat the proposed Festival credit as a variable in Reish Lakish’s question to Rabbi Yohanan. The nazirite declaration begins a separate case. The fragment settles neither question. -/
namespace Talmud.OneThankOfferingAndTwoObligations
open Catalog

def words : List String := ["כדבעא", "מניה", "רבי", "שמעון", "בן", "לקיש", "מר'", "יוחנן", "האומר", "הרי", "עלי", "תודה", "ואצא", "בה", "ידי", "חגיגה", "הריני", "נזיר"]

abbrev outstanding (dualCredit : Bool) : Nat := 2 - (if dualCredit then 2 else 1)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 2).take 4 = ["רבי", "שמעון", "בן", "לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["מר'", "יוחנן"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 8 = ["האומר", "הרי", "עלי", "תודה", "ואצא", "בה", "ידי", "חגיגה"]) ∧
    (outstanding c = 0 ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 4 = ["ואצא", "בה", "ידי", "חגיגה"] ∧
     (words.drop 16).take 2 = ["הריני", "נזיר"]) ∧
    (outstanding false = outstanding true + 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneThankOfferingAndTwoObligations
