import VerifiedTalmud.Catalog
/-! 38b:7–8. A true flag marks a soaked wafer and a false flag matza cooked without dissolving. The second paragraph limits the dispute to matza, where the taste is required. -/
namespace Talmud.SoakedWaferAndCooked
open Catalog

def paragraph7 : List String := ["ואני", "אומר", "במחלוקת", "שנויה", "דתניא", "יוצאין", "ברקיק", "השרוי", "ובמבושל", "שלא", "נמוח", "דברי", "ר\"מ", "ור'", "יוסי", "אומר", "יוצאים", "ברקיק", "השרוי", "אבל", "לא", "במבושל", "אע\"פ", "שלא", "נמוח"]
def paragraph8 : List String := ["ולא", "היא", "דכ\"ע", "שלקות", "מברכין", "עליהן", "בפה\"א", "ועד", "כאן", "לא", "קאמר", "ר'", "יוסי", "התם", "אלא", "משום", "דבעינן", "טעם", "מצה", "וליכא", "אבל", "הכא", "אפי'", "רבי", "יוסי", "מודה"]

def words : List String := paragraph7 ++ paragraph8
abbrev meir (_soaked : Bool) := true
abbrev yose (soaked : Bool) := soaked

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 11).take 2 = ["דברי", "ר\"מ"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 14).take 1 = ["יוסי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 16).take 6 = ["יוצאים", "ברקיק", "השרוי", "אבל", "לא", "במבושל"]) ∧
    (yose s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 40).take 5 = ["משום", "דבעינן", "טעם", "מצה", "וליכא"]) ∧
    (meir s ≠ yose s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SoakedWaferAndCooked
