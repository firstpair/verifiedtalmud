import VerifiedTalmud.Catalog
/-! 12b:7. Fix the initial purpose and vary only the subsequent surplus. Compare cutting wood with grinding flour. Neither rule licenses work originally intended for later use. -/
namespace Talmud.SurplusesOfFlourAndFirewood
open Catalog

def words : List String := ["ת\"ר", "טוחנין", "במועד", "לצורך", "המועד", "ושלא", "לצורך", "המועד", "אסור", "ואם", "טחן", "והותיר", "הרי", "זה", "מותר", "קוצצין", "עצים", "במועד", "לצורך", "המועד", "ושלא", "לצורך", "המועד", "אסור", "ואם", "קצץ", "והותיר", "הרי", "זה", "מותר"]

inductive Task61 where | grind | cut deriving DecidableEq
open Task61
abbrev permitted61 (_task : Task61) (needed _leftover : Bool) := needed

theorem textualCase (n : Bool) :
    ((words.drop 1).take 14 = ["טוחנין", "במועד", "לצורך", "המועד", "ושלא", "לצורך", "המועד", "אסור", "ואם", "טחן", "והותיר", "הרי", "זה", "מותר"]) ∧
    (permitted61 grind n true = permitted61 grind n false) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (n a b : Bool) :
    ((words.drop 15).take 15 = ["קוצצין", "עצים", "במועד", "לצורך", "המועד", "ושלא", "לצורך", "המועד", "אסור", "ואם", "קצץ", "והותיר", "הרי", "זה", "מותר"]) ∧
    (permitted61 cut n a = permitted61 grind n b ∧ (permitted61 cut n a = true ↔ n = true)) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases a <;> cases b <;> decide

end Talmud.SurplusesOfFlourAndFirewood
