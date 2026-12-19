import VerifiedTalmud.Catalog
/-! 102a:11. The discussion follows Rabbi Yaakov’s report in Rabbi Meir’s name. If the extra layer were an intrinsic scriptural defect in the shoe, even completed ḥalitza would fail this test. The replies mention concern about a torn shoe or a partial shoe. Model these as possible reasons for a precaution when the shoe actually used is sound. -/
namespace Talmud.TheUpperAndTheStrap
open Catalog

def words : List String := ["אילימא", "משום", "דהויא", "פנתא", "מעל", "וארקתא", "מעל", "דמעל", "והתורה", "אמרה", "מעל", "ולא", "מעל", "דמעל", "אי", "הכי", "אפילו", "דיעבד", "נמי", "לא"]

def context102ap9 : List String := ["אמר", "לי", "ראיתי", "שחלץ", "הרבה", "פעמים", "במנעל", "או", "בסנדל", "אמר", "לי", "וכי", "חולצין", "במנעל", "והתורה", "אמרה", "נעלו", "ולא", "מנעלו", "אמרתי", "לו", "א\"כ", "מה", "ראה", "ר'", "מאיר", "לומר", "חלצה", "במנעל", "חליצתה", "כשירה"]
def context102ap10 : List String := ["רבי", "יעקב", "אומר", "משמו", "חולצין", "במנעל", "לכתחלה", "ומאן", "דאמר", "לכתחלה", "לא", "מאי", "טעמא"]
def context102ap12 : List String := ["גזירה", "משום", "מנעל", "מרופט"]
def context102ap13 : List String := ["אי", "נמי", "משום", "חצי", "מנעל"]
def allowed (prior intrinsic precaution : Bool) := !intrinsic && !(prior && precaution)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context102ap9.drop 24).take 2 = ["ר'", "מאיר"]) else
  if p = «rabbi-yaakov-b-qorshai» then decide ((context102ap10.drop 0).take 2 = ["רבי", "יעקב"]) else
  false

theorem textualCase (intrinsic precaution : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yaakov-b-qorshai» = true ∧
     (words.drop 3).take 5 = ["פנתא", "מעל", "וארקתא", "מעל", "דמעל"] ∧
     (words.drop 10).take 4 = ["מעל", "ולא", "מעל", "דמעל"] ∧
     (words.drop 14).take 6 = ["אי", "הכי", "אפילו", "דיעבד", "נמי", "לא"]) ∧
    (((context102ap9.drop 27).take 4 = ["חלצה", "במנעל", "חליצתה", "כשירה"] ∧ (context102ap10.drop 4).take 3 = ["חולצין", "במנעל", "לכתחלה"]) ∧ (allowed false intrinsic precaution = true ↔ intrinsic = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases intrinsic <;> cases precaution <;> decide

theorem consequence (defect caution : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yaakov-b-qorshai» = true ∧
     (words.drop 14).take 6 = ["אי", "הכי", "אפילו", "דיעבד", "נמי", "לא"]) ∧
    (((context102ap12.drop 0).take 4 = ["גזירה", "משום", "מנעל", "מרופט"] ∧ (context102ap13.drop 0).take 5 = ["אי", "נמי", "משום", "חצי", "מנעל"]) ∧ ((allowed true defect caution = false ∧ allowed false defect caution = true) ↔ defect = false ∧ caution = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases defect <;> cases caution <;> decide

end Talmud.TheUpperAndTheStrap
