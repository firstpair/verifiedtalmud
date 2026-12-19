import VerifiedTalmud.Catalog
/-! 4a:9–10. When and where found. Asked. -/
namespace Talmud.AsWhenAndWhereFound
open Catalog

def paragraph9 : List String := ["ותני", "עלה", "כשעת", "מציאתן", "ובמקום", "מציאתן"]
def paragraph10 : List String := ["וכי", "תימא", "הני", "מילי", "לשרוף", "אבל", "לתלות", "תלינן", "ומי", "תלינן"]

def words : List String := paragraph9 ++ paragraph10
abbrev attribute4905 : Bool := false

theorem textualCase  :
    ((words.drop 2).take 4 = ["כשעת", "מציאתן", "ובמקום", "מציאתן"]) ∧
    (attribute4905 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 2 = ["ומי", "תלינן"]) ∧
    (attribute4905 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AsWhenAndWhereFound
