import VerifiedTalmud.Catalog
/-! 43b:19. Assume eligible participants and a fixed minimum to fill the gap. Compare only the proposed route through the enclosed space. Treat the stated full line as a threshold. This tests the premise of the question without resolving the rule. -/
namespace Talmud.ACompleteLineOfPeople
open Catalog

def words : List String := ["אילימא", "בדמלו", "גברי", "עסקינן", "וקא", "מבעיא", "ליה", "הלכתא", "כרבן", "גמליאל"]

abbrev reaches (accepts : Bool) (people needed : Nat) := accepts = true ∧ needed ≤ people

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 8).take 2 = ["כרבן", "גמליאל"]) else
  false

theorem textualCase (p n : Nat) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 0).take 4 = ["אילימא", "בדמלו", "גברי", "עסקינן"] ∧
     (words.drop 7).take 3 = ["הלכתא", "כרבן", "גמליאל"]) ∧
    ((reaches true p n ∧ ¬ reaches false p n) ↔ n ≤ p) := by
  refine ⟨by decide, ?_⟩
  simp [reaches]

theorem consequence (p n : Nat) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 1).take 3 = ["בדמלו", "גברי", "עסקינן"]) ∧
    ((¬ reaches true p n ∧ reaches true (p+1) n) ↔ n = p+1) := by
  refine ⟨by decide, ?_⟩
  simp [reaches]; omega

end Talmud.ACompleteLineOfPeople
