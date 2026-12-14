import VerifiedTalmud.Catalog
/-! 81a:6. A true flag records a bad report about a person. Mar Zutra’s practice applies the verse to the person concerned. The comparison uses only the report. -/
namespace Talmud.BadReportLashes
open Catalog

def words : List String := ["אמר", "רב", "מלקין", "על", "לא", "טובה", "השמועה", "שנאמר", "(שמואל", "א", "ב,", "כד)", "אל", "בני", "כי", "לא", "טובה", "השמועה", "מר", "זוטרא", "מותיב", "לה", "אפסירה", "על", "כתפיה", "ומקרי", "ליה", "אל", "בני"]

abbrev lashes (badReport : Bool) := badReport

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["אמר", "רב"]) else
  if p = «mar-zutra» then decide ((words.drop 19).take 1 = ["זוטרא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 2).take 5 = ["מלקין", "על", "לא", "טובה", "השמועה"]) ∧
    (lashes r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 18).take 11 = ["מר", "זוטרא", "מותיב", "לה", "אפסירה", "על", "כתפיה", "ומקרי", "ליה", "אל", "בני"]) ∧
    (lashes a ≠ lashes b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.BadReportLashes
