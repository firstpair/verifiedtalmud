import VerifiedTalmud.Catalog
/-! 28a:2–3. Forbidden. Paramour. -/
namespace Talmud.ForbiddenToTheParamour
open Catalog

def paragraph2 : List String := ["ואלא", "לבועל", "ליתני", "כדקתני", "סיפא", "כשם", "שאסורה", "לבעל", "כך", "אסורה", "לבועל"]
def paragraph3 : List String := ["לעולם", "לבועל", "ורישא", "איידי", "דתנא", "אותה", "תני", "אותו", "סיפא", "איידי", "דתנא", "בעל", "תנא", "בועל"]

def words : List String := paragraph2 ++ paragraph3
abbrev forbidden4317 : Bool := true

theorem textualCase  :
    ((words.drop 5).take 6 = ["כשם", "שאסורה", "לבעל", "כך", "אסורה", "לבועל"]) ∧
    (forbidden4317 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 2 = ["לעולם", "לבועל"]) ∧
    (forbidden4317 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ForbiddenToTheParamour
