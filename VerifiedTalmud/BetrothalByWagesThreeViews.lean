import VerifiedTalmud.Catalog
/-! 99b:3–4. View zero is the first teaching, which accepts wages for future work only. View one is Rabbi Natan, who accepts neither. No gem is added here. View two is Rabbi Yehuda HaNasi: wages do not betroth her whether the work is past or future, but a gem of his own that he adds does. -/
namespace Talmud.BetrothalByWagesThreeViews
open Catalog

def paragraph3 : List String := ["ובפלוגתא", "דהני", "תנאי", "דתניא", "בשכר", "שעשיתי", "עמך", "אינה", "מקודשת", "בשכר", "שאעשה", "עמך", "מקודשת", "רבי", "נתן", "אומר", "בשכר", "שאעשה", "עמך", "אינה", "מקודשת", "וכל", "שכן", "בשכר", "שעשיתי", "עמך"]
def paragraph4 : List String := ["ורבי", "יהודה", "הנשיא", "אומר", "באמת", "אמרו", "בין", "בשכר", "שעשיתי", "עמך", "ובין", "בשכר", "שאעשה", "עמך", "אינה", "מקודשת", "ואם", "הוסיף", "לה", "נופך", "משלו", "מקודשת"]

def words : List String := paragraph3 ++ paragraph4
abbrev betrothed (view : Nat) (futureWork addedGem : Bool) : Bool := if view = 0 then futureWork else if view = 1 then false else addedGem

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 13).take 3 = ["רבי", "נתן", "אומר"]) else
  if p = «rabi» then decide ((words.drop 26).take 3 = ["ורבי", "יהודה", "הנשיא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 13).take 8 = ["רבי", "נתן", "אומר", "בשכר", "שאעשה", "עמך", "אינה", "מקודשת"]) ∧
    (betrothed 0 f false = f ∧ betrothed 1 f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f g : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 42).take 6 = ["ואם", "הוסיף", "לה", "נופך", "משלו", "מקודשת"]) ∧
    (betrothed 2 f g = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases g <;> decide

end Talmud.BetrothalByWagesThreeViews
