import VerifiedTalmud.Catalog
/-! 25a:16–17. Distinguish the initial report from the response of the southern colleagues. -/
namespace Talmud.ThreeWaivers
open Catalog

def words : List String := ["וכשבאתי", "אצל", "חבירי", "שבדרום", "על", "שנים", "הודו", "לי", "ועל", "זקן", "ממרא", "לא", "הודו", "לי", "שלא", "ירבו", "מחלוקת", "בישראל"]

inductive Case where | warning | elder | son deriving DecidableEq
def initial (p : Person) : List Case := if p = «rabbi-yoshiah» then [.warning,.elder,.son] else []
def accepted (p : Person) := (initial p).filter (· != .elder)
theorem difference (c : Case) : (c ∈ initial «rabbi-yoshiah» ∧ c ∉ accepted «rabbi-yoshiah») ↔ c = .elder := by
  cases c <;> decide
theorem surviving : accepted «rabbi-yoshiah» = [.warning,.son] ∧ words[5]? = some "שנים" ∧
    words[11]? = some "לא" := by decide

end Talmud.ThreeWaivers
