import VerifiedTalmud.Catalog
/-! 36b:12. The flag says the oath names each claim separately; four claims are named. An oath naming each makes him liable for each; a single oath on the whole demand makes him liable once. The count equals the number of separately named claims, and is one when the oath covers them together. -/
namespace Talmud.DepositTheftRobberyAndLossSeparately
open Catalog

def words : List String := ["תן", "לי", "פקדון", "ותשומת", "יד", "גזל", "ואבידה", "שיש", "לי", "בידך", "שבועה", "שאין", "לך", "בידי", "אינו", "חייב", "אלא", "אחת", "שבועה", "שאין", "לך", "בידי", "פקדון", "ותשומת", "יד", "וגזל", "ואבידה", "חייב", "על", "כל", "אחת", "ואחת"]

abbrev offerings (separate : Bool) (kinds : Nat) : Nat := if separate then kinds else 1

theorem textualCase  :
    ((words.drop 18).take 14 = ["שבועה", "שאין", "לך", "בידי", "פקדון", "ותשומת", "יד", "וגזל", "ואבידה", "חייב", "על", "כל", "אחת", "ואחת"]) ∧
    (offerings true 4 = 4 ∧ offerings false 4 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Nat) :
    ((words.drop 14).take 4 = ["אינו", "חייב", "אלא", "אחת"]) ∧
    (offerings true k = k ∧ offerings false k = 1) := by
  refine ⟨by decide, ?_⟩
  simp [offerings]

end Talmud.DepositTheftRobberyAndLossSeparately
