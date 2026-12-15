import VerifiedTalmud.Catalog
/-! 11a:3–4. Without evidentiary consequences the two alternatives allow even slaves or require Levites. Unrestricted refers only to this status test. Require the platform to be reliable for each enabled inference. Tithe eligibility here requires Levite status. -/
namespace Talmud.MusiciansAsEvidenceOfLineage
open Catalog

def paragraph3 : List String := ["ותסברא", "רבי", "יוסי", "מאי", "קסבר", "אי", "קסבר", "עיקר", "שירה", "בפה", "עבדים", "סגיא", "אי", "קסבר", "עיקר", "שירה", "בכלי", "לוים", "בעינן"]
def paragraph4 : List String := ["לעולם", "קסבר", "עיקר", "שירה", "בפה", "והכא", "במעלין", "מדוכן", "ליוחסין", "ולמעשרות", "קמיפלגי"]

def words : List String := paragraph3 ++ paragraph4
inductive Requirement where | unrestricted | lineage | levite deriving DecidableEq
abbrev threshold (vocal inferLineage inferTithe : Bool) := if !vocal || inferTithe then Requirement.levite else if inferLineage then .lineage else .unrestricted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 5).take 7 = ["אי", "קסבר", "עיקר", "שירה", "בפה", "עבדים", "סגיא"] ∧
     (words.drop 14).take 5 = ["עיקר", "שירה", "בכלי", "לוים", "בעינן"]) ∧
    (threshold v false false ≠ .lineage) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (l t : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 21).take 9 = ["עיקר", "שירה", "בפה", "והכא", "במעלין", "מדוכן", "ליוחסין", "ולמעשרות", "קמיפלגי"]) ∧
    (threshold true l t = .lineage ↔ l = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases t <;> decide

end Talmud.MusiciansAsEvidenceOfLineage
