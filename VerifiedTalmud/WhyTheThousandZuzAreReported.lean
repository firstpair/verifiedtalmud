import VerifiedTalmud.Catalog
/-! 41b:9. The aligned question identifies Rabban Gamliel as the buyer of the lulav. Assume a voluntary purchase cannot exceed what the buyer is willing to pay. Then every proposed ceiling below a thousand fails. The passage reads the price as evidence of devotion. A willingness to pay still more is equally compatible with this purchase. No general price requirement follows. -/
namespace Talmud.WhyTheThousandZuzAreReported
open Catalog

def words : List String := ["למה", "לי", "למימר", "שלקחו", "באלף", "זוז", "להודיעך", "כמה", "מצות", "חביבות", "עליהן"]

abbrev compatible915 (spent willing : Nat) := spent ≤ willing

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 3).take 3 = ["שלקחו", "באלף", "זוז"]) else
  false

theorem textualCase (w ceiling : Nat) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 0).take 6 = ["למה", "לי", "למימר", "שלקחו", "באלף", "זוז"]) ∧
    (compatible915 1000 w → ceiling < 1000 → ceiling < w) := by
  refine ⟨by decide, ?_⟩
  unfold compatible915
  omega

theorem consequence (n : Nat) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 6).take 5 = ["להודיעך", "כמה", "מצות", "חביבות", "עליהן"]) ∧
    (compatible915 1000 1000 ∧ compatible915 1000 (1001+n) ∧ 1000 < 1001+n) := by
  refine ⟨by decide, ?_⟩
  unfold compatible915
  omega

end Talmud.WhyTheThousandZuzAreReported
