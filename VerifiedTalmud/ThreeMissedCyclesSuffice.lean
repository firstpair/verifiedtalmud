import VerifiedTalmud.Catalog
/-! 46a:11. A woman who passed three expected cycles without bleeding is impure only from the time she sees. The tanna (רבי אלעזר here; the Mishna in Niddah reads Eliezer) is left unnamed. Three expected cycles. -/
namespace Talmud.ThreeMissedCyclesSuffice
open Catalog

def words : List String := ["והתנן", "רבי", "אלעזר", "אומר", "כל", "אשה", "שעברו", "עליה", "שלש", "עונות", "דייה", "שעתה"]

abbrev dayaShata (missedCycles : Nat) : Bool := decide (3 ≤ missedCycles)
abbrev cycles : Nat := 3

theorem textualCase (n : Nat) :
    ((words.drop 10).take 2 = ["דייה", "שעתה"]) ∧
    (dayaShata (n + 3) = true ∧ dayaShata 2 = false) := by
  refine ⟨by decide, ?_⟩
  simp [dayaShata]

theorem consequence (n : Nat) :
    ((words.drop 6).take 4 = ["שעברו", "עליה", "שלש", "עונות"]) ∧
    (n = cycles → n = 3) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  rfl

end Talmud.ThreeMissedCyclesSuffice
