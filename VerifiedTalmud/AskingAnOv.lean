import VerifiedTalmud.Catalog
/-! 65b:13. Asker. Inquiring of dead. -/
namespace Talmud.AskingAnOv
open Catalog

def words : List String := ["שואל", "אוב", "היינו", "ודורש", "אל", "המתים"]

abbrev same5174 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["שואל", "אוב"]) ∧
    (same5174 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 4 = ["היינו", "ודורש", "אל", "המתים"]) ∧
    (same5174 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AskingAnOv
