import VerifiedTalmud.Catalog
/-! 31a:5–7. The flags mark that he comes from a court case and that he comes from a conclusive halakha. Only a conclusive halakha, not judgment, is a fit prelude. The flags mark that a woman saw a drop of blood and that it was only the size of a mustard seed. Even so small a drop leads her to count seven clean days. -/
namespace Talmud.PrayAfterAConclusiveHalakha
open Catalog

def paragraph5 : List String := ["ת\"ר", "אין", "עומדין", "להתפלל", "לא", "מתוך", "דין", "ולא", "מתוך", "דבר", "הלכה", "אלא", "מתוך", "הלכה", "פסוקה"]
def paragraph6 : List String := ["והיכי", "דמי", "הלכה", "פסוקה"]
def paragraph7 : List String := ["אמר", "אביי", "כי", "הא", "דר'", "זירא", "דאמר", "ר'", "זירא", "בנות", "ישראל", "החמירו", "על", "עצמן", "שאפילו", "רואות", "טיפת", "דם", "כחרדל", "יושבת", "עליה", "שבעה", "נקיים"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev mayPray (fromJudgment conclusiveHalakha : Bool) : Bool := !fromJudgment && conclusiveHalakha
abbrev sevenClean (sawDrop mustardSize : Bool) : Bool := sawDrop || (sawDrop && mustardSize)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 20).take 1 = ["אביי"]) else
  if p = «rav-zera» then decide ((words.drop 24).take 1 = ["זירא"]) else
  false

theorem textualCase (j c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 11).take 4 = ["אלא", "מתוך", "הלכה", "פסוקה"]) ∧
    (mayPray j c = true → c = true ∧ j = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases c <;> decide

theorem consequence (d : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 38).take 4 = ["יושבת", "עליה", "שבעה", "נקיים"]) ∧
    (sevenClean d true = sevenClean d false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.PrayAfterAConclusiveHalakha
