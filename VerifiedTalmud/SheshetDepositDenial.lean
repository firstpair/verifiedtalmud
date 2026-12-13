import VerifiedTalmud.Catalog
/-! 105b:19. For the ground Rav Sheshet gives, liability for an unavoidable loss follows the denial of a deposit. The change from acknowledging to denying matters to this test only with a deposit and such a loss. The question distinguishes a prohibition of denial from its monetary consequence. The denial can occur without the particular accidental loss being considered. -/
namespace Talmud.SheshetDepositDenial
open Catalog

def words : List String := ["אמר", "רב", "ששת", "הכופר", "בפקדון", "נעשה", "עליו", "גזלן", "וחייב", "באונסין", "ותנא", "תונא", "וכחש", "בה", "למדנו", "עונש", "אזהרה", "מנין", "תלמוד", "לומר", "(ויקרא", "יט,", "יא)", "לא", "תכחשו", "מאי", "לאו", "לעונש", "ממון"]

def liable (deposit denial accident : Bool) := deposit && denial && accident

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 1).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase (d a : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 3).take 7 = ["הכופר", "בפקדון", "נעשה", "עליו", "גזלן", "וחייב", "באונסין"]) ∧
    (liable d true a ≠ liable d false a ↔ d = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases a <;> decide

theorem consequence (denial loss : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 12).take 6 = ["וכחש", "בה", "למדנו", "עונש", "אזהרה", "מנין"] ∧
     (words.drop 23).take 6 = ["לא", "תכחשו", "מאי", "לאו", "לעונש", "ממון"]) ∧
    ((denial = true ∧ liable true denial loss = false) ↔ denial = true ∧ loss = false) := by
  refine ⟨by decide, ?_⟩
  cases denial <;> cases loss <;> decide

end Talmud.SheshetDepositDenial
