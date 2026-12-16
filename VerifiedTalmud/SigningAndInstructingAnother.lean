import VerifiedTalmud.Catalog
/-! 67a:12. The first flag selects a field sale or a divorce document. The cited baraita dismisses the particular suspicion about the signatories themselves in both cases. The answer distinguishes personally committing the act from verbally directing a third party who is unaware of the defect. -/
namespace Talmud.SigningAndInstructingAnother
open Catalog

def words : List String := ["ומי", "חיישינן", "והתניא", "עדים", "החתומין", "על", "שדה", "מקח", "ועל", "גט", "אשה", "לא", "חשו", "חכמים", "לדבר", "זה", "מעשה", "לא", "עבדי", "דבורא", "קאמרי"]

abbrev concern615 (_field indirect : Bool) := indirect

theorem textualCase (f : Bool) :
    ((words.drop 3).take 13 = ["עדים", "החתומין", "על", "שדה", "מקח", "ועל", "גט", "אשה", "לא", "חשו", "חכמים", "לדבר", "זה"]) ∧
    (concern615 f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    ((words.drop 16).take 5 = ["מעשה", "לא", "עבדי", "דבורא", "קאמרי"]) ∧
    (concern615 false false ≠ concern615 false true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SigningAndInstructingAnother
