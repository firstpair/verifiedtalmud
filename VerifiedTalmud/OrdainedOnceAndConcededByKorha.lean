import VerifiedTalmud.Catalog
/-! 30b:4–6. He does not require witnesses to see together, the main part of testimony, so a fortiori not to testify together; the first flag marks joint seeing, the second that telling is the lesser part. Since he ascended he does not descend; Rabbi Zeira infers that once ordained one remains ordained. The second flag marks the weak report. -/
namespace Talmud.OrdainedOnceAndConcededByKorha
open Catalog

def paragraph4 : List String := ["אמר", "ליה", "בני", "אמור", "לי", "כיצד", "שמעת", "א\"ל", "כך", "שמעתי", "שמודה", "ר'", "יהושע", "בן", "קרחה", "לרבי", "נתן"]
def paragraph5 : List String := ["אמר", "לזה", "הוצרכתי", "השתא", "ומה", "עיקר", "ראיה", "בהדי", "הדדי", "אמר", "ר'", "יהושע", "בן", "קרחה", "לא", "בעינן", "הגדה", "מיבעיא"]
def paragraph6 : List String := ["א\"ל", "הואיל", "ועלית", "לא", "תרד", "אמר", "ר'", "זירא", "שמע", "מינה", "גברא", "רבה", "כיון", "דסמיך", "סמיך"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev mustTellTogether (jointSeeing tellingLighter : Bool) := jointSeeing || !tellingLighter
abbrev staysOrdained (ordained weakReport : Bool) := ordained

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 12).take 3 = ["יהושע", "בן", "קרחה"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 15).take 2 = ["לרבי", "נתן"]) else
  if p = «rav-zera» then decide ((words.drop 42).take 3 = ["זירא", "שמע", "מינה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 20).take 6 = ["השתא", "ומה", "עיקר", "ראיה", "בהדי", "הדדי"]) ∧
    (mustTellTogether false t = !t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 36).take 4 = ["הואיל", "ועלית", "לא", "תרד"]) ∧
    (staysOrdained true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.OrdainedOnceAndConcededByKorha
