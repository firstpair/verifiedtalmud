import VerifiedTalmud.Catalog
/-! 28b:1. Model availability of the stated defense alone, without drawing conclusions about other grounds of exemption. Keep the scope of this clause restricted to the injured person. -/
namespace Talmud.GroundAsTheCauseOfInjury
open Catalog

def words : List String := ["אבל", "הוא", "עצמו", "פטור", "קרקע", "עולם", "הזיקתו"]

abbrev groundDefense (personal ground : Bool) := personal && ground

theorem textualCase (g : Bool) :
    ((words.drop 0).take 4 = ["אבל", "הוא", "עצמו", "פטור"] ∧
     (words.drop 4).take 3 = ["קרקע", "עולם", "הזיקתו"]) ∧
    (groundDefense true g = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    ((words.drop 4).take 3 = ["קרקע", "עולם", "הזיקתו"]) ∧
    (groundDefense false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.GroundAsTheCauseOfInjury
