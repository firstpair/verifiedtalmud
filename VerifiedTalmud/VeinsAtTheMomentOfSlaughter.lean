import VerifiedTalmud.Catalog
/-! 28b:4–6. The first flag marks the reason that the blood must drain. The second marks the reading of “until he cuts” as an act of slaughter. The flags mark puncturing the veins and doing so at the moment of slaughter. -/
namespace Talmud.VeinsAtTheMomentOfSlaughter
open Catalog

def paragraph4 : List String := ["למימרא", "דטעמא", "דרבי", "יהודה", "משום", "דם", "הוא", "והתנן", "רבי", "יהודה", "אומר", "עד", "שישחוט", "את", "הוורידין"]
def paragraph5 : List String := ["אימא", "עד", "שינקב", "את", "הוורידין", "ומאי", "עד", "שישחוט", "עד", "שינקוב", "בשעת", "שחיטה"]
def paragraph6 : List String := ["תא", "שמע", "וורידין", "בשחיטה", "דברי", "ר'", "יהודה", "אימא", "וורידין", "צריך", "לנקבן", "בשעת", "שחיטה", "דברי", "רבי", "יהודה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev conflict (reasonIsBlood wordingMeansSlaughter : Bool) := reasonIsBlood && wordingMeansSlaughter
abbrev valid (veinsPunctured atSlaughter : Bool) := veinsPunctured && atSlaughter

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 5 = ["רבי", "יהודה", "אומר", "עד", "שישחוט"]) else
  false

theorem textualCase (b w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 7 = ["רבי", "יהודה", "אומר", "עד", "שישחוט", "את", "הוורידין"]) ∧
    (conflict b w = true ↔ (b = true ∧ w = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases w <;> decide

theorem consequence (p s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 35).take 5 = ["וורידין", "צריך", "לנקבן", "בשעת", "שחיטה"]) ∧
    (valid p s = true ↔ (p = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

end Talmud.VeinsAtTheMomentOfSlaughter
