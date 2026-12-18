import VerifiedTalmud.Catalog
import VerifiedTalmud.ReleaseAndAcceptance
/-! 37a:17. The aligned reference is Sheviit 10:8. The opening words at 37b:1 place the declaration of release before the debtor’s response. Apply the two-step model from 37b:1. The formula on 37a introduces the source and the next paragraph supplies its content. -/
namespace Talmud.TheMishnaIntroducedBeforeTheRelease
open Catalog

def words : List String := ["תנן", "התם"]

abbrev next1656 := Talmud.ReleaseAndAcceptance.paragraph1
abbrev accept1656 := Talmud.ReleaseAndAcceptance.mayAccept

theorem textualCase  :
    ((words.drop 0).take 2 = ["תנן", "התם"]) ∧
    (next1656.take 4 = ["המחזיר","חוב","לחבירו","בשביעית"] ∧ (next1656.drop 7).take 2 = ["משמט","אני"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    ((words.drop 0).take 2 = ["תנן", "התם"]) ∧
    (accept1656 c true ≠ accept1656 c false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheMishnaIntroducedBeforeTheRelease
