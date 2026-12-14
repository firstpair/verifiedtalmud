import VerifiedTalmud.Catalog
/-! 48b:4–5. Views: 0 the first tanna, wages for future work betroth and past work does not; 1 Rabbi Natan (rabbi-natan-habavli), even future wages do not. In this model neither added anything extra. The first flag marks wages for future work, the second that he added something of his own. Rabbi Yehuda HaNasi: past or future makes no difference; she is betrothed only if he added something of his own. -/
namespace Talmud.BetrothalWithWagesForWork
open Catalog

def paragraph4 : List String := ["ובפלוגתא", "דהני", "תנאי", "דתניא", "בשכר", "שעשיתי", "עמך", "אינה", "מקודשת", "בשכר", "שאעשה", "עמך", "מקודשת", "ר'", "נתן", "אומר", "בשכר", "שאעשה", "עמך", "אינה", "מקודשת", "וכל", "שכן", "בשכר", "שעשיתי", "עמך"]
def paragraph5 : List String := ["רבי", "יהודה", "הנשיא", "אומר", "באמת", "אמרו", "בין", "בשכר", "שעשיתי", "בין", "בשכר", "שאעשה", "עמך", "אינה", "מקודשת", "ואם", "הוסיף", "לה", "נופך", "משלו", "מקודשת"]

def words : List String := paragraph4 ++ paragraph5
abbrev betrothed (view : Nat) (futureWork addedExtra : Bool) : Bool := if view = 0 then futureWork || addedExtra else addedExtra
abbrev rabbiRule (futureWork addedExtra : Bool) : Bool := betrothed 2 futureWork addedExtra

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 13).take 3 = ["ר'", "נתן", "אומר"]) else
  if p = «rabi» then decide ((words.drop 26).take 4 = ["רבי", "יהודה", "הנשיא", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 4).take 9 = ["בשכר", "שעשיתי", "עמך", "אינה", "מקודשת", "בשכר", "שאעשה", "עמך", "מקודשת"]) ∧
    (betrothed 0 true false = true ∧ betrothed 0 false false = false ∧ betrothed 1 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f a : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 41).take 6 = ["ואם", "הוסיף", "לה", "נופך", "משלו", "מקודשת"]) ∧
    (rabbiRule f a = rabbiRule (!f) a ∧ (rabbiRule f a = true ↔ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases a <;> decide

end Talmud.BetrothalWithWagesForWork
