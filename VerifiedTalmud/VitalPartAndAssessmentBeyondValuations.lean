import VerifiedTalmud.Catalog
/-! 4b:21–23. Under Rava’s reading the significance of a vital part controls the amount even without eligibility for a fixed valuation. Compare whole-person liability by reason of the specified part only. -/
namespace Talmud.VitalPartAndAssessmentBeyondValuations
open Catalog

def paragraph21 : List String := ["(ויקרא", "כז,", "ג)", "והיה", "ערכך", "לרבות", "טומטום", "ואנדרוגינוס", "לדמים", "דמים", "למה", "לי", "קרא", "לא", "יהא", "אלא", "דמי", "דיקלא", "אילו", "אמר", "דמי", "דיקלא", "מי", "לא", "יהיב"]
def paragraph22 : List String := ["אמר", "רבא", "לומר", "שנידון", "בכבודו"]
def paragraph23 : List String := ["סד\"א", "נדר", "בערכך", "כתיב", "כל", "שישנו", "בערכין", "נידון", "בכבודו", "וכל", "שאינו", "בערכין", "אינו", "נידון", "בכבודו"]

def words : List String := paragraph21 ++ paragraph22 ++ paragraph23
abbrev wholeDue (extended eligible vital : Bool) := vital && (extended || eligible)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 26).take 1 = ["רבא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 5).take 4 = ["לרבות", "טומטום", "ואנדרוגינוס", "לדמים"] ∧
     (words.drop 25).take 5 = ["אמר", "רבא", "לומר", "שנידון", "בכבודו"]) ∧
    (wholeDue true false v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (e v : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 34).take 11 = ["כל", "שישנו", "בערכין", "נידון", "בכבודו", "וכל", "שאינו", "בערכין", "אינו", "נידון", "בכבודו"]) ∧
    (wholeDue true e v ≠ wholeDue false e v ↔ e = false ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases v <;> decide

end Talmud.VitalPartAndAssessmentBeyondValuations
