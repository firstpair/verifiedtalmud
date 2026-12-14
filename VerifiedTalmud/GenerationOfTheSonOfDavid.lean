import VerifiedTalmud.Catalog
/-! 97a:4–5. They go from town to town. No one shows them favor. The flags record turning from evil and living among people. -/
namespace Talmud.GenerationOfTheSonOfDavid
open Catalog

def paragraph4 : List String := ["(תהלים", "פט,", "נב)", "(אשר", "חרפו", "אויביך", "ה'", "אשר", "חרפו", "עקבות", "משיחך)", "תניא", "ר'", "יהודה", "אומר", "דור", "שבן", "דוד", "בא", "בו", "בית", "הוועד", "יהיה", "לזנות", "והגליל", "יחרב", "והגבלן", "יאשם", "ואנשי", "גבול", "יסובבו", "מעיר", "לעיר", "ולא", "יחוננו", "וחכמת", "הסופרים", "תסרח", "ויראי", "חטא", "ימאסו", "ופני", "הדור", "כפני", "כלב"]
def paragraph5 : List String := ["והאמת", "נעדרת", "שנאמר", "(ישעיהו", "נט,", "טו)", "ותהי", "האמת", "נעדרת", "(וסר", "מרע", "משתולל)", "מאי", "ותהי", "האמת", "נעדרת", "אמרי", "דבי", "רב", "מלמד", "שנעשית", "עדרים", "עדרים", "והולכת", "לה", "מאי", "וסר", "מרע", "משתולל", "אמרי", "דבי", "ר'", "שילא", "כל", "מי", "שסר", "מרע", "משתולל", "על", "הבריות"]

def words : List String := paragraph4 ++ paragraph5
abbrev forsaken (wanders pitied : Bool) := wanders && !pitied
abbrev derided (shunsEvil amongPeople : Bool) := shunsEvil && amongPeople

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 12).take 3 = ["ר'", "יהודה", "אומר"]) else
  if p = «rabbi-sheila» then decide ((words.drop 75).take 3 = ["דבי", "ר'", "שילא"]) else
  false

theorem textualCase (w p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-sheila» = true ∧
     (words.drop 28).take 7 = ["ואנשי", "גבול", "יסובבו", "מעיר", "לעיר", "ולא", "יחוננו"]) ∧
    (forsaken w p = true ↔ w = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases p <;> decide

theorem consequence (s p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-sheila» = true ∧
     (words.drop 78).take 7 = ["כל", "מי", "שסר", "מרע", "משתולל", "על", "הבריות"]) ∧
    (derided s p = true ↔ s = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

end Talmud.GenerationOfTheSonOfDavid
