import VerifiedTalmud.Catalog
/-! 118b:21–22. The house that covers both is impure, as the halves join. The first flag is that one tent covers both; the second follows Yehuda ben Nekosa. He asks how two bones could join to make an olive-bulk, so in his view they do not. Plain Rabbi Yaakov in this Tannaitic source is taken to be Rabbi Yaakov ben Korshai. -/
namespace Talmud.TwoBonesUnderOneTent
open Catalog

def paragraph21 : List String := ["מיתיבי", "ב'", "עצמות", "ועליהן", "ב'", "חצאי", "זיתים", "והכניס", "ראשיהן", "ב'", "לבית", "והבית", "מאהיל", "עליהן", "הבית", "טמא"]
def paragraph22 : List String := ["יהודה", "בן", "נקוסא", "אומר", "משום", "רבי", "יעקב", "היאך", "שני", "עצמות", "מצטרפין", "לכזית"]

def words : List String := paragraph21 ++ paragraph22
abbrev joins (sameTent nekosaView : Bool) := sameTent && !nekosaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehuda-b-nekosa» then decide ((words.drop 16).take 4 = ["יהודה", "בן", "נקוסא", "אומר"]) else
  if p = «rabbi-yaakov-b-qorshai» then decide ((words.drop 20).take 3 = ["משום", "רבי", "יעקב"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yehuda-b-nekosa» = true ∧
     inPassage «rabbi-yaakov-b-qorshai» = true ∧
     (words.drop 11).take 5 = ["והבית", "מאהיל", "עליהן", "הבית", "טמא"]) ∧
    (joins true false = true ∧ joins false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehuda-b-nekosa» = true ∧
     inPassage «rabbi-yaakov-b-qorshai» = true ∧
     (words.drop 23).take 5 = ["היאך", "שני", "עצמות", "מצטרפין", "לכזית"]) ∧
    (joins s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TwoBonesUnderOneTent
