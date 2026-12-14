import VerifiedTalmud.Catalog
/-! 85b:5. The flags record adopting Rabbi Meir’s rule about unfit slaughter and the Sages’ rule about the mother’s slaughter. Dropping either premise is enough. -/
namespace Talmud.RabbiCombinesTwoViews
open Catalog

def words : List String := ["לא", "צריכא", "דרבי", "סבר", "לה", "כר'", "מאיר", "וסבר", "לה", "כרבנן", "סבר", "לה", "כרבי", "מאיר", "דאמר", "שחיטה", "שאינה", "ראויה", "שמה", "שחיטה", "וסבר", "לה", "כרבנן", "דאמרי", "שחיטת", "אמו", "מטהרתו"]

abbrev combined (meirRule sagesRule : Bool) := meirRule && sagesRule

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 2).take 2 = ["דרבי", "סבר"]) else
  if p = «rabbi-meir» then decide ((words.drop 6).take 1 = ["מאיר"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 10).take 10 = ["סבר", "לה", "כרבי", "מאיר", "דאמר", "שחיטה", "שאינה", "ראויה", "שמה", "שחיטה"]) ∧
    (combined a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 20).take 7 = ["וסבר", "לה", "כרבנן", "דאמרי", "שחיטת", "אמו", "מטהרתו"]) ∧
    (combined a b = false ↔ a = false ∨ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RabbiCombinesTwoViews
