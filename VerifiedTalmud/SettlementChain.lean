import VerifiedTalmud.Catalog
/-! 10a:1. TRANSMISSION The two payments are transmitted through the same three authorities. -/
namespace Talmud.SettlementChain
open Catalog

def words : List String := ["איתמר", "אמר", "רב", "נחמן", "אמר", "שמואל", "משום", "רבי", "שמעון", "בן", "אלעזר", "חכמים", "תקנו", "להם", "לבנות", "ישראל", "לבתולה", "מאתים", "ולאלמנה", "מנה"]

def chain := [«rav-nachman-b-yaakov»,«shmuel-(amora)»,«rabbi-shimon-b-elazar»]
def follows (a b : Person) := (a,b) ∈ chain.zip chain.tail

theorem middle (p : Person) : (follows «rav-nachman-b-yaakov» p ∧ follows p «rabbi-shimon-b-elazar») ↔ p = «shmuel-(amora)» := by
  have e : «rav-nachman-b-yaakov» ≠ «shmuel-(amora)» := by decide
  simp [follows,chain,e]; grind

theorem distinct : follows «rav-nachman-b-yaakov» «shmuel-(amora)» ∧ follows «shmuel-(amora)» «rabbi-shimon-b-elazar» ∧ ¬follows «rav-nachman-b-yaakov» «rabbi-shimon-b-elazar» ∧
    words[17]? = some "מאתים" ∧ words[19]? = some "מנה" := by unfold follows; decide

end Talmud.SettlementChain
