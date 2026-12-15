import VerifiedTalmud.Catalog
/-! 73b:17–18. The first flag says the offering is a priest’s, the second that Rabbi Shimon’s view is followed. On his view a handful is removed even from a priest’s offering. Rabbi Shimon of the mishna is taken to be Rabbi Shimon bar Yoḥai. The service of the sinner’s offering is valid when done by the priest himself; for an Israelite’s offering a handful is removed on every view. -/
namespace Talmud.PriestsSinnerMealOfferingForRabbiShimon
open Catalog

def paragraph17 : List String := ["רבי", "שמעון", "אומר", "מנחת", "חוטא", "של", "כהנים", "[וכו']:", "מנא", "הני", "מילי"]
def paragraph18 : List String := ["דתנו", "רבנן", "(ויקרא", "ה,", "יג)", "והיתה", "לכהן", "כמנחה", "שתהא", "עבודתה", "כשרה", "בו"]

def words : List String := paragraph17 ++ paragraph18
abbrev handfulRemoved (priestsOffering shimonView : Bool) : Bool := !priestsOffering || shimonView

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 7 = ["רבי", "שמעון", "אומר", "מנחת", "חוטא", "של", "כהנים"]) ∧
    (handfulRemoved true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 19).take 4 = ["שתהא", "עבודתה", "כשרה", "בו"]) ∧
    (handfulRemoved false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PriestsSinnerMealOfferingForRabbiShimon
