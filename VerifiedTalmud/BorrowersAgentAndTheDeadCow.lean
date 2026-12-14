import VerifiedTalmud.Catalog
/-! 104a:5–6. The first flag marks the view that an agent acquires for his principal, the second delivery through the borrower’s agent; the mishna exempts him, as if agents did not acquire. Rav Ḥisda holds that one acquires through an agent appointed before witnesses; with that flag true and delivery through the agent, the borrower would be liable, which differs from the mishna’s exemption. -/
namespace Talmud.BorrowersAgentAndTheDeadCow
open Catalog

def paragraph5 : List String := ["תנן", "השואל", "את", "הפרה", "ושילחה", "ביד", "בנו", "ביד", "עבדו", "ביד", "שלוחו", "או", "ביד", "בנו", "ביד", "עבדו", "ביד", "שלוחו", "של", "שואל", "ומתה", "פטור"]
def paragraph6 : List String := ["האי", "שלוחו", "היכי", "דמי", "אי", "דלא", "עשה", "בעדים", "מנא", "ידעינן", "אלא", "דעשה", "בעדים", "וקתני", "דפטור", "קשיא", "לרב", "חסדא"]

def words : List String := paragraph5 ++ paragraph6
abbrev borrowerLiable (agentAcquires sentViaBorrowersAgent : Bool) := agentAcquires && sentViaBorrowersAgent

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 37).take 3 = ["קשיא", "לרב", "חסדא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 16).take 6 = ["ביד", "שלוחו", "של", "שואל", "ומתה", "פטור"]) ∧
    (borrowerLiable false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 37).take 3 = ["קשיא", "לרב", "חסדא"]) ∧
    (borrowerLiable true true ≠ borrowerLiable false true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BorrowersAgentAndTheDeadCow
