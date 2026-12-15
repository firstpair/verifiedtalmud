import VerifiedTalmud.Catalog
/-! 90b:12. Assume the described animal conditions and consider only the actor who did neither subsequent form of work. Track threshing and leading in the respective cases. The model records only liability under the cited baraita. -/
namespace Talmud.PreparingAndPerformingTheWork
open Catalog

def words : List String := ["תנו", "רבנן", "החוסם", "את", "הפרה", "והמזווג", "בכלאים", "פטור", "ואינו", "לוקה", "אלא", "דש", "ומנהיג", "בלבד"]

abbrev liable (thresh drive : Bool) := thresh || drive

theorem textualCase  :
    ((words.drop 2).take 8 = ["החוסם", "את", "הפרה", "והמזווג", "בכלאים", "פטור", "ואינו", "לוקה"]) ∧
    (liable false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t d : Bool) :
    ((words.drop 10).take 4 = ["אלא", "דש", "ומנהיג", "בלבד"]) ∧
    (liable t d = false ↔ t = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases d <;> decide

end Talmud.PreparingAndPerformingTheWork
