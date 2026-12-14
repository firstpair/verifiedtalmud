import VerifiedTalmud.Catalog
/-! 115a:9–10. The first flag selects Rabbi Shimon’s view; the second says the widow is wealthy. Rabbi Yehuda forbids it whether she is poor or wealthy. Rabbi Shimon permits taking collateral from a wealthy widow but not from a poor one, whose collateral must be returned daily and whose name would suffer among her neighbours. -/
namespace Talmud.CollateralFromAWealthyWidow
open Catalog

def paragraph9 : List String := ["גמ'", "ת\"ר", "אלמנה", "בין", "שהיא", "ענייה", "בין", "שהיא", "עשירה", "אין", "ממשכנין", "אותה", "דברי", "ר'", "יהודה"]
def paragraph10 : List String := ["ר\"ש", "אומר", "עשירה", "ממשכנין", "אותה", "ענייה", "אין", "ממשכנין", "אותה", "שאתה", "חייב", "להחזיר", "לה", "ואתה", "משיאה", "שם", "רע", "בשכנותיה"]

def words : List String := paragraph9 ++ paragraph10
abbrev mayTakeWidowsCollateral (shimonView wealthy : Bool) : Bool := shimonView && wealthy

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 12).take 3 = ["דברי", "ר'", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 15).take 3 = ["ר\"ש", "אומר", "עשירה"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 9).take 6 = ["אין", "ממשכנין", "אותה", "דברי", "ר'", "יהודה"]) ∧
    (mayTakeWidowsCollateral false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 17).take 7 = ["עשירה", "ממשכנין", "אותה", "ענייה", "אין", "ממשכנין", "אותה"]) ∧
    (mayTakeWidowsCollateral true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.CollateralFromAWealthyWidow
