import VerifiedTalmud.Catalog
/-! 10b:3–4. The two repetitions of the double-substitute formula receive opposite conclusions. The first school prohibits and the second permits. This paragraph proposes a parallel. The next reply supplies a countermodel in which both accept foreign origin but disagree about actual usage of the secondary forms. -/
namespace Talmud.TheProposedParallelForVowSubstitutes
open Catalog

def paragraph3 : List String := ["לימא", "כתנאי", "בית", "שמאי", "אומרים", "כינויי", "כינויין", "אסורין", "ובית", "הלל", "אומרים", "כינויי", "כינויין", "מותרין"]
def paragraph4 : List String := ["מאי", "לאו", "מאן", "דאמר", "כינויי", "כינויין", "אסורין", "קסבר", "(כינויי)", "כינויין", "לשון", "אומות", "הן,", "ולמאן", "דאמר", "מותרים", "קסבר", "לשון", "שבדו", "להן", "חכמים"]

def words : List String := paragraph3 ++ paragraph4
abbrev binding180 (foreign spoken : Bool) := foreign && spoken

theorem textualCase  :
    ((words.drop 2).take 6 = ["בית", "שמאי", "אומרים", "כינויי", "כינויין", "אסורין"] ∧
     (words.drop 8).take 6 = ["ובית", "הלל", "אומרים", "כינויי", "כינויין", "מותרין"]) ∧
    ((paragraph3.filter (· == "כינויי")).length = 2 ∧ paragraph3[7]? = some "אסורין" ∧ paragraph3.getLast? = some "מותרין") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 4 = ["כינויין", "לשון", "אומות", "הן,"] ∧
     (words.drop 31).take 4 = ["לשון", "שבדו", "להן", "חכמים"]) ∧
    (binding180 true true = true ∧ binding180 true false = false ∧ binding180 true false = binding180 false true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheProposedParallelForVowSubstitutes
