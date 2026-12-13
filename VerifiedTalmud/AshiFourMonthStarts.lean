import VerifiedTalmud.Catalog
/-! 8a:2. Read Rav Ashi’s four month beginnings as distinct. No two designated entries can coincide, illustrated by the first and third. Rotating the order changes no distinctness condition. This leaves identification of the four months to the surrounding discussion. -/
namespace Talmud.AshiFourMonthStarts
open Catalog

def words : List String := ["ורב", "אשי", "אמר", "ארבע", "ראשי", "השנים", "הם", "שהן", "בארבע", "ראשי", "חדשים"]

def differentStarts (a b c d : Nat) := [a,b,c,d].Nodup

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 1 = ["אשי"]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 3).take 3 = ["ארבע", "ראשי", "השנים"] ∧
     (words.drop 8).take 3 = ["בארבע", "ראשי", "חדשים"]) ∧
    (differentStarts a b c d → a ≠ c ∧ b ≠ d) := by
  refine ⟨by decide, ?_⟩
  simp [differentStarts]
  omega

theorem consequence (a b c d : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 3).take 8 = ["ארבע", "ראשי", "השנים", "הם", "שהן", "בארבע", "ראשי", "חדשים"]) ∧
    (differentStarts a b c d ↔ differentStarts b c d a) := by
  refine ⟨by decide, ?_⟩
  simp [differentStarts]
  omega

end Talmud.AshiFourMonthStarts
